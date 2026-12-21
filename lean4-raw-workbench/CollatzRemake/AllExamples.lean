import CollatzRemake.p01__Graph1_Binary.Examples
import CollatzRemake.p02__Bridges.Examples
import CollatzRemake.p03__Graph2_Towers.Examples
import CollatzRemake.p04__Graph3_Ternary.Examples
import CollatzRemake.p04__Graph3_Ternary.Theorems

namespace CollatzRemake.AllExamples

def runAll : IO Unit := do
  IO.println "=================================================================="
  IO.println "  1. БИНАРНЫЙ ГРАФ (p01__Graph1_Binary: [N] и [N.5])"
  IO.println "=================================================================="
  CollatzRemake.p01__Graph1_Binary.Examples.run

  IO.println "\n=================================================================="
  IO.println "  2. МОСТ К НАТУРАЛЬНЫМ ЧИСЛАМ (Bridges: cltzStep и InRootTree)"
  IO.println "=================================================================="
  CollatzRemake.p02__Bridges.Examples.run

  IO.println "\n=================================================================="
  IO.println "  3. ПРОМЕЖУТОЧНЫЙ ГРАФ БАШЕН (Graph2_Towers: бесконечные вееры)"
  IO.println "===================================p01__Graph1_Binary==============================="
  CollatzRemake.p03__Graph2_Towers.Examples.run

  IO.println "\n=================================================================="
  IO.println "  4. ФИНАЛЬНЫЙ ТЕРНАРНЫЙ ГРАФ НЕЧЁТНЫХ ЧИСЕЛ (p04__Graph3_Ternary)"
  IO.println "=================================================================="
  CollatzRemake.p04__Graph3_Ternary.Examples.run


end CollatzRemake.AllExamples
