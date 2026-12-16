import CollatzRemake

import CollatzRemake.Graph1_Binary.Examples
import CollatzRemake.Graph2_Towers.Examples
import CollatzRemake.Graph3_Ternary.Examples
import CollatzRemake.Graph3_Mosaic.Examples
import CollatzRemake.Graph4_Unrestricted.Examples
import CollatzRemake.Graph5_NormalWords.Examples
import CollatzRemake.Graph5_FactorSurface.Examples
import CollatzRemake.Graph6_Permutohedron.Examples
import CollatzRemake.Graph7_ResonanceGroup.Examples
import CollatzRemake.Graph8_MacroTree.Examples
import CollatzRemake.Graph9_twoAdicConjugacy.Examples
import CollatzRemake.Graph10_MergeUltrametric.Examples
import CollatzRemake.Graph12_PermutohedronOrder.Examples
import CollatzRemake.Graph14_Crystallography.Examples
import CollatzRemake.Graph15_SimplicialRenormalization.Examples
import CollatzRemake.Bridges.Examples

import CollatzRemake.AllExamples

import CollatzRemake.HyperCollatz.EnergyGraph
import CollatzRemake.HyperCollatz.Examples
import CollatzRemake.HyperCollatz.SimplexSieve
import CollatzRemake.HyperCollatz.RenormalizationTower
import CollatzRemake.HyperCollatz.TopLevelBurnout
import CollatzRemake.HyperCollatz.MatrixSemigroup
import CollatzRemake.HyperCollatz.CycleBurnout
import CollatzRemake.HyperCollatz.MagmaIdeals
import CollatzRemake.HyperCollatz.RadicalPruning
import CollatzRemake.HyperCollatz.LeftAnnihilators
import CollatzRemake.HyperCollatz.CoreAnatomy
import CollatzRemake.HyperCollatz.SupercriticalCycles
import CollatzRemake.HyperCollatz.ThreeAdicSkeleton
import CollatzRemake.HyperCollatz.ResonantAutomaton
import CollatzRemake.HyperCollatz.KeySpectrum
import CollatzRemake.HyperCollatz.AutonomousTail
import CollatzRemake.HyperCollatz.TapeClosure
import CollatzRemake.HyperCollatz.FractalCantorAttractor
import CollatzRemake.HyperCollatz.CantorSubshift

import CollatzRemake.CantorShift.RationalRays
import CollatzRemake.CantorShift.HardProbes
import CollatzRemake.CantorShift.UltrametricDynamics
import CollatzRemake.CantorShift.AdelicBalance
import CollatzRemake.CantorShift.AdelicTubeVolume
import CollatzRemake.CantorShift.HeteroclinicCost
import CollatzRemake.CantorShift.AdelicSlipBarrier
import CollatzRemake.CantorShift.SubwordComplexity
import CollatzRemake.CantorShift.PrePeakEscape
import CollatzRemake.CantorShift.GlobalAdelicRunout
import CollatzRemake.CantorShift.PiecewiseAdelicBurnout
import CollatzRemake.CantorShift.TransferOperator
import CollatzRemake.CantorShift.CarryBoundaryDefect
import CollatzRemake.CantorShift.AutonomousExtinction
import CollatzRemake.CantorShift.AdelicFinale
import CollatzRemake.CantorShift.MetricDescentBridge

import CollatzRemake.Atlas

import CollatzRemake.MembraneClaim.Core
import CollatzRemake.MembraneClaim.InverseFormulas
import CollatzRemake.MembraneClaim.AdelicMembrane
import CollatzRemake.MembraneClaim.AnnihilatingConstants
import CollatzRemake.MembraneClaim.StructuralIsomorphism
import CollatzRemake.MembraneClaim.PhaseCriterion
import CollatzRemake.MembraneClaim.AdelicTorus
import CollatzRemake.MembraneClaim.UniversalHypertorus
import CollatzRemake.MembraneClaim.MultiAdicEngine
import CollatzRemake.MembraneClaim.CrossTorusProjection
import CollatzRemake.MembraneClaim.BiDirectionalInfinite
import CollatzRemake.MembraneClaim.HypertorusLift
import CollatzRemake.MembraneClaim.VariableAxisHypertorus
import CollatzRemake.MembraneClaim.VariableMultiTorus
import CollatzRemake.MembraneClaim.CanonicalBasisCriterion
import CollatzRemake.MembraneClaim.TorusNeighborhoodDecoder
import CollatzRemake.MembraneClaim.ProjectionMorphismLaw
import CollatzRemake.MembraneClaim.DegeneratePairing
import CollatzRemake.MembraneClaim.RayAlgebra
import CollatzRemake.MembraneClaim.MembraneDiscreteAtlas
import CollatzRemake.MembraneClaim.BiSystemVerdict


--- easter-eggs
-- I
import CollatzRemake.MembraneClaim.TransmembraneBridgeGate
-- II
import CollatzRemake.MembraneClaim.DiscretePadicResplice
-- III
import CollatzRemake.MembraneClaim.AbcHypertorusResonance


import CollatzRemake.HypertorusCoreSpec


def main : IO Unit := do
  --CollatzRemake.Graph1_Binary.Examples.run
  --CollatzRemake.Graph2_Towers.Examples.run
  --CollatzRemake.Graph3_Ternary.Examples.run
  --CollatzRemake.Graph3_Mosaic.Examples.run
  --CollatzRemake.Graph4_Unrestricted.Examples.run
  --CollatzRemake.Graph5_NormalWords.Examples.run
  --CollatzRemake.Graph5_FactorSurface.Examples.run
  --CollatzRemake.Graph6_Permutohedron.Examples.run
  --CollatzRemake.Graph7_ResonanceGroup.Examples.run
  --CollatzRemake.Graph8_MacroTree.Examples.run
  --CollatzRemake.Graph9_twoAdicConjugacy.Examples.run
  --CollatzRemake.Graph10_MergeUltrametric.Examples.run
  --CollatzRemake.Graph12_PermutohedronOrder.Examples.run
  --CollatzRemake.Graph15_SimplicialRenormalization.Examples.run

  --CollatzRemake.Graph14_Crystallography.Examples.run

  --CollatzRemake.AllExamples.runAll
  --CollatzRemake.Bridges.MosaicResolver.run
  --CollatzRemake.Bridges.LSystemToNat.run
  --CollatzRemake.Atlas.run

  --CollatzRemake.HyperCollatz.EnergyGraph.run
  --CollatzRemake.HyperCollatz.Examples.run
  --CollatzRemake.HyperCollatz.SimplexSieve.run
  --CollatzRemake.HyperCollatz.RenormalizationTower.run
  --CollatzRemake.HyperCollatz.TopLevelBurnout.run
  --CollatzRemake.HyperCollatz.MatrixSemigroup.run
  --CollatzRemake.HyperCollatz.CycleBurnout.run
  --CollatzRemake.HyperCollatz.MagmaIdeals.run
  --CollatzRemake.HyperCollatz.RadicalPruning.run
  --CollatzRemake.HyperCollatz.LeftAnnihilators.run
  --CollatzRemake.HyperCollatz.CoreAnatomy.run
  --CollatzRemake.HyperCollatz.SupercriticalCycles.run
  --CollatzRemake.HyperCollatz.ThreeAdicSkeleton.run
  --CollatzRemake.HyperCollatz.ResonantAutomaton.run
  --CollatzRemake.HyperCollatz.KeySpectrum.run
  --CollatzRemake.HyperCollatz.AutonomousTail.run
  --CollatzRemake.HyperCollatz.TapeClosure.run
  --CollatzRemake.HyperCollatz.FractalCantorAttractor.run
  --CollatzRemake.HyperCollatz.CantorSubshift.run

  --CollatzRemake.CantorShift.RationalRays.run
  --CollatzRemake.CantorShift.HardProbes.run
  --CollatzRemake.CantorShift.UltrametricDynamics.run
  --CollatzRemake.CantorShift.AdelicBalance.run
  --CollatzRemake.CantorShift.AdelicTubeVolume.run
  --CollatzRemake.CantorShift.HeteroclinicCost.run
  --CollatzRemake.CantorShift.AdelicSlipBarrier.run
  --CollatzRemake.CantorShift.SubwordComplexity.run
  --CollatzRemake.CantorShift.PrePeakEscape.run
  --CollatzRemake.CantorShift.GlobalAdelicRunout.run
  --CollatzRemake.CantorShift.PiecewiseAdelicBurnout.run
  --CollatzRemake.CantorShift.TransferOperator.run
  --CollatzRemake.CantorShift.CarryBoundaryDefect.run
  --CollatzRemake.CantorShift.AutonomousExtinction.run
  --CollatzRemake.CantorShift.AdelicFinale.run
  --CollatzRemake.CantorShift.MetricDescentBridge.run


  -- CollatzRemake.MembraneClaim.Core.run
  -- CollatzRemake.MembraneClaim.InverseFormulas.run
  -- CollatzRemake.MembraneClaim.AdelicMembrane.run
  -- CollatzRemake.MembraneClaim.AnnihilatingConstants.run
  -- CollatzRemake.MembraneClaim.StructuralIsomorphism.run
  -- CollatzRemake.MembraneClaim.PhaseCriterion.run
  -- CollatzRemake.MembraneClaim.AdelicTorus.run
  -- CollatzRemake.MembraneClaim.UniversalHypertorus.run
  -- CollatzRemake.MembraneClaim.MultiAdicEngine.run
  -- CollatzRemake.MembraneClaim.CrossTorusProjection.run
  -- CollatzRemake.MembraneClaim.BiDirectionalInfinite.run
  -- CollatzRemake.MembraneClaim.HypertorusLift.run
  -- CollatzRemake.MembraneClaim.VariableAxisHypertorus.run
  -- CollatzRemake.MembraneClaim.VariableMultiTorus.run
  --CollatzRemake.MembraneClaim.CanonicalBasisCriterion.run
  --CollatzRemake.MembraneClaim.TorusNeighborhoodDecoder.run
  --CollatzRemake.MembraneClaim.ProjectionMorphismLaw.run
  --CollatzRemake.MembraneClaim.DegeneratePairing.run
  --CollatzRemake.MembraneClaim.RayAlgebra.run
  --CollatzRemake.MembraneClaim.MembraneDiscreteAtlas.run
  --CollatzRemake.MembraneClaim.BiSystemVerdict.run

  -- but may be??
  --CollatzRemake.MembraneClaim.TransmembraneBridgeGate.run
  --CollatzRemake.MembraneClaim.DiscretePadicResplice.run


  --AbcHypertorusResonance.scanAbcHits 600
  --AbcHypertorusResonance.RayAnnihilatorAndFractionalSpectrum.runRayAnnihilatorAbcDemo
  --AbcHypertorusResonance.CrossTorusIncompatibilityPrinciple.runAnnihilatorIncompatibilityDemo
  --AbcHypertorusResonance.NatBridgeAndAbcEquivalence.runNatBridgeDemo 500
  --AbcHypertorusResonance.ClassicalAbcAndDerivatives.runClassicalAbcDerivativesDemo 300
  --AbcHypertorusResonance.EpsilonAndConstantSpectrum.runEpsilonConstantSpectrumDemo 250
  --AbcHypertorusResonance.SmoothRayConstantEnvelope.runSmoothEnvelopeDemo 180
  --AbcHypertorusResonance.AbcStructuralAnatomy.runAbcPolyphonicAnatomyDemo
  --AbcHypertorusResonance.RayTowerTaxAndPlateauMechanism.runTowerVsSpectrumDemo

  HypertorusCore.runCoreSpecSelfTest

#eval main
--#print axioms CollatzRemake.Graph6_Permutohedron.Theorems.wordSumS_swap_adj

-- #check CollatzRemake.Graph1_Binary.Theorems.stepDown_valid
-- #check CollatzRemake.Graph1_Binary.Theorems.parent_valid
-- #check CollatzRemake.Graph1_Binary.Theorems.parent_stepDown
-- #check CollatzRemake.Graph1_Binary.Theorems.stepDown_parent
-- #check CollatzRemake.Graph1_Binary.Theorems.no_diamond_children
-- #check CollatzRemake.Graph1_Binary.Theorems.stepDown_injective
-- #check CollatzRemake.Graph1_Binary.Theorems.no_downward_cycle_step
