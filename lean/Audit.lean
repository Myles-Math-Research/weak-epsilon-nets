import Realize

namespace Nets
theorem acceptedProjection : Projection := projection
theorem acceptedTransfer : Transfer := transfer
theorem acceptedBound : Target := main_bound
theorem acceptedSix : Six := six
theorem acceptedConstant (r : ℝ) (hr : 2 ≤ r) : Hard 6 r (r^2/15-r) := six_constant r hr
end Nets

#print axioms Nets.tangent
#print axioms Nets.stable
#print axioms Nets.collision
#print axioms Nets.projection
#print axioms Nets.transfer
#print axioms Nets.lower_transfer
#print axioms Nets.vars_card
#print axioms Nets.vertex_chart
#print axioms Nets.support
#print axioms Nets.replace_point
#print axioms Nets.local_code
#print axioms Nets.code_bound
#print axioms Nets.tally
#print axioms Nets.grid_bound
#print axioms Nets.main_bound
#print axioms Nets.six
#print axioms Nets.clipped_bound
#print axioms Nets.sharp_six
#print axioms Nets.uniform_fractional
#print axioms Nets.p_h
#print axioms Nets.rounding
#print axioms Nets.copies
#print axioms Nets.stableFamily
#print axioms Nets.collision_dep
#print axioms Nets.sparse_count
#print axioms Nets.weighted_projection
#print axioms Nets.charge
#print axioms Nets.line
#print axioms Nets.shared_flat
#print axioms Nets.zero_face
#print axioms Nets.available
#print axioms Nets.charged_transfer
#print axioms Nets.improved_six
#print axioms Nets.shear
#print axioms Nets.odd_round
#print axioms Nets.finite_round
#print axioms Nets.pair_abs
#print axioms Nets.one_row
#print axioms Nets.block_bound
#print axioms Nets.layer
#print axioms Nets.total_bound
#print axioms Nets.mean_loss
#print axioms Nets.explicit_six
#print axioms Nets.interval
#print axioms Nets.sym_finite
#print axioms Nets.total_finite
#print axioms Nets.exact_shift
#print axioms Nets.sum_each
#print axioms Nets.grid_realized
#print axioms Nets.six_constant
#print axioms Nets.acceptedConstant
#print axioms Nets.acceptedProjection
#print axioms Nets.acceptedTransfer
#print axioms Nets.acceptedBound
#print axioms Nets.acceptedSix
