import CollatzRemake.Graph1_Binary.Examples
import CollatzRemake.Bridges.Examples
import CollatzRemake.Graph2_Towers.Examples
import CollatzRemake.Graph3_Ternary.Examples
import CollatzRemake.Graph3_Ternary.Theorems

namespace CollatzRemake.AllExamples

def runAll : IO Unit := do
  IO.println "=================================================================="
  IO.println "  1. БИНАРНЫЙ ГРАФ (Graph1_Binary: [N] и [N.5])"
  IO.println "=================================================================="
  CollatzRemake.Graph1_Binary.Examples.run

  IO.println "\n=================================================================="
  IO.println "  2. МОСТ К НАТУРАЛЬНЫМ ЧИСЛАМ (Bridges: cltzStep и InRootTree)"
  IO.println "=================================================================="
  CollatzRemake.Bridges.Examples.run

  IO.println "\n=================================================================="
  IO.println "  3. ПРОМЕЖУТОЧНЫЙ ГРАФ БАШЕН (Graph2_Towers: бесконечные вееры)"
  IO.println "=================================================================="
  CollatzRemake.Graph2_Towers.Examples.run

  IO.println "\n=================================================================="
  IO.println "  4. ФИНАЛЬНЫЙ ТЕРНАРНЫЙ ГРАФ НЕЧЁТНЫХ ЧИСЕЛ (Graph3_Ternary)"
  IO.println "=================================================================="
  CollatzRemake.Graph3_Ternary.Examples.run


end CollatzRemake.AllExamples
