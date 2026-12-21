namespace Hlm.Story.Corpus

structure Chapter where
  first : Nat
  lines : Array String

def header (n : Nat) : String := Id.run do
  let digits := #["零","一","二","三","四","五","六","七","八","九"]
  let tens := n / 10
  let units := n % 10
  if n < 10 then return s!"第{digits[units]!}回"
  if n ≥ 100 then return s!"第一{digits[tens % 10]!}{digits[units]!}回"
  let left := if tens == 1 then "" else digits[tens]!
  let right := if units == 0 then "" else digits[units]!
  return s!"第{left}十{right}回"

def index (raw : String) : Except String (Array Chapter) := do
  let mut chapters : Array Chapter := #[]
  let mut lines := #[]
  let mut first := 0
  let mut num := 0
  for (line,i) in (raw.splitOn "\n").zipIdx do
    if line.startsWith "*** END OF THE PROJECT GUTENBERG" then break
    let text := line.trimAsciiEnd.toString
    if text.startsWith "第" then
      let title := header (num + 1)
      if text == title || text.startsWith (title ++ "　") || text.startsWith (title ++ " ") then
        if num > 0 then chapters := chapters.push ⟨first,lines⟩
        first := i + 1
        num := num + 1
        lines := #[]
    if num > 0 then lines := lines.push text
  unless num == 120 do throw s!"底本只识别到 {num} 回"
  return chapters.push ⟨first,lines⟩

def read : IO (Array Chapter) := do
  IO.ofExcept (index (← IO.FS.readFile "corpus/24264.txt"))

def locate (chapters : Array Chapter) (n : Nat) (term : String) : Except String String := do
  unless n > 0 && n ≤ chapters.size do throw "回目应在 1 至 120 之间"
  let some ch := chapters[n-1]? | throw "回目越界"
  let mut hits := #[]
  for (line,i) in ch.lines.toList.zipIdx do
    if !term.isEmpty && line.contains term then
      hits := hits.push s!"{ch.first+i}  {line}"
  let last := ch.first + ch.lines.size - 1
  let summary := s!"{ch.lines[0]!}  corpus/24264.txt  第{ch.first}至{last}行"
  if term.isEmpty then return summary
  return String.intercalate "\n" (summary :: s!"匹配 {hits.size} 行" :: hits.toList)

end Hlm.Story.Corpus
