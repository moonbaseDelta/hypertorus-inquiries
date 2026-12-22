import CollatzRemake.p01__Graph1_Binary.f003e__Examples
import CollatzRemake.p02__Bridges.f005e__Examples
import CollatzRemake.p03__Graph2_Towers.f008e__Examples
import CollatzRemake.p04__Graph3_Ternary.f012e__Examples
import CollatzRemake.p04__Graph3_Ternary.f011t__Theorems

namespace CollatzRemake.f013e__AllExamples

def runAll : IO Unit := do
  IO.println "=================================================================="
  IO.println "  1. БИНАРНЫЙ ГРАФ (p01__Graph1_Binary: [N] и [N.5])"
  IO.println "=================================================================="
  CollatzRemake.p01__Graph1_Binary.f003e__Examples.run

  IO.println "\n=================================================================="
  IO.println "  2. МОСТ К НАТУРАЛЬНЫМ ЧИСЛАМ (Bridges: cltzStep и InRootTree)"
  IO.println "=================================================================="
  CollatzRemake.p02__Bridges.f005e__Examples.run

  IO.println "\n=================================================================="
  IO.println "  3. ПРОМЕЖУТОЧНЫЙ ГРАФ БАШЕН (Graph2_Towers: бесконечные вееры)"
  IO.println "===================================p01__Graph1_Binary==============================="
  CollatzRemake.p03__Graph2_Towers.f008e__Examples.run

  IO.println "\n=================================================================="
  IO.println "  4. ФИНАЛЬНЫЙ ТЕРНАРНЫЙ ГРАФ НЕЧЁТНЫХ ЧИСЕЛ (p04__Graph3_Ternary)"
  IO.println "=================================================================="
  CollatzRemake.p04__Graph3_Ternary.f012e__Examples.run


end CollatzRemake.f013e__AllExamples
