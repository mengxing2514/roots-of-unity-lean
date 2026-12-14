module

import UnityRelations
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/- Print the main statements and their definitions. A proposition taken
as a hypothesis is visible in the type, even when the proof uses only
standard axioms. -/
#check Unity.theorem_1_1
#print Unity.RootColour.IsRoot
#print Unity.RootColour.sumFibre
#print Unity.RootColour.CountBound
#print Unity.WeightedField.cyclotomicUnion
#print Unity.WeightedField.orderedFibre
#print Unity.WeightedField.FixedBound
#print axioms Unity.theorem_1_1

#check Unity.theorem_1_2
#print Unity.Growth.Minimal
#print Unity.Growth.Rotates
#print Unity.Growth.MinimalWord
#print Unity.Growth.rotationSetoid
#print Unity.Growth.RotationClass
#print Unity.Growth.N
#print Unity.Growth.tupleBag
#print Unity.Growth.Ordered
#print Unity.Growth.Mone
#print Unity.Growth.root
#print Unity.Growth.normalized
#print axioms Unity.theorem_1_2

#check Unity.theorem_1_3
#print Unity.Colouring13.Independent
#print Unity.Colouring13.alpha
#print Unity.Colouring13.Palette
#print Unity.Colouring13.chromatic
#print Unity.Colouring13.ratios
#print Unity.Colouring13.fractional
#print Unity.Colouring13.Target
#print axioms Unity.theorem_1_3

#check Unity.theorem_1_4
#check Unity.theorem_1_5
#print Unity.Variable.Normalized
#print Unity.Variable.Minimal
#print Unity.Variable.Bounded
#print Unity.Variable.Distinct
#print Unity.Variable.RootOn
#print Unity.Variable.Rational
#print Unity.Variable.ExactOrder
#print Unity.Variable.Single
#print Unity.PrimeProducts.primeSet
#print Unity.PrimeProducts.rho
#print axioms Unity.theorem_1_4
#print axioms Unity.theorem_1_5

/- Selected intermediate results. -/
#print axioms Unity.HeightUniform.height
#print axioms Unity.RationalUpper.uniform
#print axioms Unity.RowSampling.bound
#print axioms Unity.ProbeSupport.bound
#print axioms Unity.LeafGeometry.bound
#print axioms Unity.LeafEnergy.concentration
#print axioms Unity.dimension_bound
#print axioms Unity.odd_model
#print axioms Unity.unit_bound
#print axioms Unity.finite_colouring
#check Unity.ColourLower.sharp_lower_majorant
#print axioms Unity.ColourLower.sharp_lower_majorant
#check Unity.ColourLower.sharp_fractional_lower_unconditional
#print axioms Unity.ColourLower.sharp_fractional_lower_unconditional
#print axioms Unity.Marked.exists_family
#print axioms Unity.Growth.uniform_lower
#print axioms Unity.Growth.rotation_limit
#print axioms Unity.Growth.ordered_limit
#print axioms Unity.Growth.critical_sum

/- These conditional estimates belong to the earlier tree argument.
The full bound has a separate proof and audit in AuditUniformCount.lean. -/
#check Unity.TreeCharge.Record.penalty_le
#check Unity.RecordMass.balance
#check Unity.RecordMass.solution_count
#print axioms Unity.TreeCharge.Record.penalty_le
#print axioms Unity.RecordMass.balance
#print axioms Unity.RecordMass.solution_count

/- An imported theorem can have its proof hidden in the public environment.
Use Lean's recorded dependencies for every exported project declaration.
Keep this command outside the library. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for modName in env.header.moduleNames, modData in env.header.moduleData do
    unless modName.getRoot == `UnityRelations do continue
    modules := modules + 1
    for name in modData.constNames do
      let extra := (← collectAxioms name).filter fun a => !allowed.contains a
      unless extra.isEmpty do
        throwError "{name} uses unexpected axioms {extra}"
      checked := checked + 1
  if checked == 0 then throwError "No project declarations were loaded"
  logInfo m!"Loaded {modules} project modules."
  logInfo m!"Checked the axiom dependencies of {checked} exported declarations."
