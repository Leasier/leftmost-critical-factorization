import Terminal
import NearDoubling
import Candidates
import Amortized

/-! Public proof entry points. Run `python3 check.py` from this directory. -/

#print axioms Leftmost.exists_early_critical
#print axioms Leftmost.leftmost_characterization
#print axioms Leftmost.leftmost
#print axioms Leftmost.unbordered_left
#print axioms Leftmost.unbordered_right
#print axioms Leftmost.gap
#print axioms Leftmost.crossing
#print axioms Leftmost.containment
#print axioms Leftmost.Event.last_unbordered
#print axioms Leftmost.exists_threshold
#print axioms Leftmost.Threshold.primitive
#print axioms Leftmost.intrinsic_spec
#print axioms Leftmost.terminal_threshold
#print axioms Leftmost.Threshold.intrinsic_eq
#print axioms Leftmost.Threshold.transfer
#print axioms Leftmost.Template.periodic_endpoints
#print axioms Leftmost.Template.periodic_square
#print axioms Leftmost.near_reuse
#print axioms Leftmost.NearReuse.unique_visit
#print axioms Leftmost.Window.short_window
#print axioms Leftmost.Window.endpoint_difference
#print axioms Leftmost.candidates_length
#print axioms Leftmost.candidates_complete
#print axioms Leftmost.Amortized.Trace.linear
