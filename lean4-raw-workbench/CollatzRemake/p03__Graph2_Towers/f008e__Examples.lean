import CollatzRemake.p03__Graph2_Towers.f007d__Defs

namespace CollatzRemake.p03__Graph2_Towers.f008e__Examples

open CollatzRemake.p00__Core
open CollatzRemake.p03__Graph2_Towers

def fmtBase (N : Nat) : String :=
  s!"[{N}] (число {2 * N - 1})"

def run : IO Unit := do
  IO.println "=== 1. Бесконечные вееры потомков (первые 5 лучей для оснований [1]..[6]) ==="
  for n in [1, 2, 3, 4, 5, 6] do
    let rays := firstChildren 5 n
    let raysStr := rays.map (fun (k, m) => s!"--(k={k})--> [{m}] ({2 * m - 1})")
    IO.println s!"Основание {fmtBase n} (mod 3 = {n % 3}):"
    if raysStr.isEmpty then
      IO.println "    (глухая башня, 0 выходов)"
    else
      for r in raysStr do
        IO.println s!"    {r}"

  IO.println "\n=== 2. Сжатый маршрут до корня от числа 25 ([13]) ==="
  let path25 := climbTowersToRoot 50 13
  for (m, kOpt) in path25 do
    match kOpt with
    | some k => IO.println s!"  {fmtBase m}  ══(спуск с этажа k={k})══▶"
    | none   => IO.println s!"  {fmtBase m}  [КОРЕНЬ]"

  IO.println "\n=== 3. Сжатый маршрут до корня от числа 12345 ([6173]) ==="
  let path12345 := climbTowersToRoot 100 6173
  IO.println s!"Всего прыжков по основаниям: {path12345.length - 1}"
  IO.println s!"Цепочка оснований: {path12345.map Prod.fst}"

end CollatzRemake.p03__Graph2_Towers.f008e__Examples
