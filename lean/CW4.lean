import CW4.UpperMain
import CW4.Lower
import CW4.UniformP
import CW4.Pad
import CW4.CompactBorrow
import CW4.Explicit
import CW4.SimpleBound

namespace CW4

/-- (A) for every m ≥ 4: the scalar shear property is an explicit premise. -/
theorem A (P : PlanarPremise) : UpperStatement :=
  A_from_explicit P

/-- Identical conclusion when P uses hidden width at most two. -/
theorem A_atMost (P : AtMostWidthPremise) : UpperStatement :=
  A P.toPlanar

/-- (B), independent of the scalar shear premise. -/
theorem B : LowerStatement :=
  lower

#print axioms CW4.A
#print axioms CW4.B
#print axioms CW4.A_atMost
#print axioms CW4.WholeAddable.borrow
#print axioms CW4.whole_minmax
#print axioms CW4.whole_distance_shears

end CW4

#print axioms CW4.A_explicit
#print axioms CW4.A_explicit_planar
#print axioms CW4.A_four_large
#print axioms CW4.A_four_small
#print axioms CW4.bound_four_large
#print axioms CW4.bound_four_small

#print axioms CW4.bound_simple

#print axioms CW4.A_four_3e9
#print axioms CW4.bound_four_3e9

#print axioms CW4.A_four_3e9_sharp
#print axioms CW4.bound_four_3e9_sharp
#print axioms CW4.FastFold.ga_fold
#print axioms CW4.FastFold.ga_unfold
#print axioms CW4.FastFold.replay_bound
#print axioms CW4.ga_orient
#print axioms CW4.ga_foldN
#print axioms CW4.oddBlock_strip
#print axioms CW4.wave_window22
#print axioms CW4.rate_from_count
