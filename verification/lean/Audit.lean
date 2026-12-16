import Main
import Factorization
import Provenance
import Examples
import PrimitiveExamples

/-! Public proof entry points. Run `python3 check.py` from this directory. -/

-- Leftmost cuts and the geometry of local periods
#print axioms Leftmost.exists_early_critical
#print axioms Leftmost.exists_late_critical
#print axioms Leftmost.critical_window
#print axioms Leftmost.end_cut_example
#print axioms Leftmost.leftmost_characterization
#print axioms Leftmost.leftmost
#print axioms Leftmost.unbordered_left
#print axioms Leftmost.unbordered_right
#print axioms Leftmost.gap
#print axioms Leftmost.crossing
#print axioms Leftmost.containment

-- Thresholds and periodic templates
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

-- Local candidates, packing and transitions
#print axioms Leftmost.Window.short_window
#print axioms Leftmost.Window.endpoint_difference
#print axioms Leftmost.candidates_length
#print axioms Leftmost.candidates_complete
#print axioms Leftmost.Slot.decode_encode
#print axioms Leftmost.pack_space
#print axioms Leftmost.readSlot_refresh
#print axioms Leftmost.readSlot_writeSlot
#print axioms Leftmost.Event.ranked
#print axioms Leftmost.Threshold.unpack
#print axioms Leftmost.Threshold.due
#print axioms Leftmost.PendingOK.select
#print axioms Leftmost.makeTarget_sound
#print axioms Leftmost.makeTarget_live
#print axioms Leftmost.near_no_overwrite
#print axioms Leftmost.LiveTarget.residual
#print axioms Leftmost.step_refines
#print axioms Leftmost.step_correct
#print axioms Leftmost.loop_correct
#print axioms Leftmost.leftmostCut_correct
#print axioms Leftmost.leftmostCut_same

-- Provenance, trace and amortization
#print axioms Leftmost.Problem.pending_origin
#print axioms Leftmost.PendingOrigin.exact
#print axioms Leftmost.PendingOrigin.due
#print axioms Leftmost.Problem.source_origin
#print axioms Leftmost.Problem.target_origin
#print axioms Leftmost.Generated.block
#print axioms Leftmost.Generated.intrinsic_eq
#print axioms Leftmost.TargetOrigin.exact
#print axioms Leftmost.TargetOrigin.rounding
#print axioms Leftmost.TargetOrigin.unique_hit
#print axioms Leftmost.Problem.provenance
#print axioms Leftmost.Problem.pending_until
#print axioms Leftmost.Problem.threshold_visited
#print axioms Leftmost.Problem.target_until
#print axioms Leftmost.Problem.short_tail
#print axioms Leftmost.Problem.trace
#print axioms Leftmost.Problem.linear
#print axioms Leftmost.Amortized.dyadic_spacing
#print axioms Leftmost.Amortized.Moves.grid
#print axioms Leftmost.Amortized.Trace.linear
#print axioms Leftmost.Amortized.Trace.fullUnits_le

-- Exact matching
#print axioms Leftmost.PrimitiveOps.Matcher.unique
#print axioms Leftmost.PrimitiveOps.RequestFits.indices
#print axioms Leftmost.PrimitiveOps.RequestFits.call_eq
#print axioms Leftmost.PrimitiveOps.SortedStream.valid
#print axioms Leftmost.PrimitiveOps.SortedStream.pause
#print axioms Leftmost.PrimitiveOps.SortedStream.resume
#print axioms Leftmost.PrimitiveOps.SortedStream.work_le
#print axioms Leftmost.GS.safe
#print axioms Leftmost.GS.Path.bound
#print axioms Leftmost.GS.common_spec
#print axioms Leftmost.GS.roots_spec
#print axioms Leftmost.GS.front_spec
#print axioms Leftmost.GS.parse_spec
#print axioms Leftmost.GS.advance_spec
#print axioms Leftmost.GS.stream_spec
#print axioms Leftmost.GS.probe_refinement
#print axioms Leftmost.GS.Reach.addresses
#print axioms Leftmost.GS.Reach.reads
#print axioms Leftmost.GS.Reach.storage
#print axioms Leftmost.PrimitiveOps.probe_spec
#print axioms Leftmost.PrimitiveOps.probe_eq
#print axioms Leftmost.PrimitiveOps.probe_covers
#print axioms Leftmost.PrimitiveOps.probe_work

-- Candidate construction and Appendices A–C
#print axioms Leftmost.PrimitiveOps.testSame_spec
#print axioms Leftmost.PrimitiveOps.candidateList_eq
#print axioms Leftmost.PrimitiveOps.candidateList_work
#print axioms Leftmost.PrimitiveOps.twoStream_spec
#print axioms Leftmost.PrimitiveOps.twoStream_work
#print axioms Leftmost.PrimitiveOps.period_spec
#print axioms Leftmost.PrimitiveOps.period_work
#print axioms Leftmost.PrimitiveOps.blockMax_spec
#print axioms Leftmost.PrimitiveOps.blockMax_work
#print axioms Leftmost.PrimitiveOps.longest_spec
#print axioms Leftmost.PrimitiveOps.longest_work
#print axioms Leftmost.PrimitiveOps.localPeriod_spec
#print axioms Leftmost.PrimitiveOps.localPeriod_work

-- Evaluator, charging and workspace
#print axioms Leftmost.TimedScan.stepCall_value
#print axioms Leftmost.TimedScan.stepCall_work
#print axioms Leftmost.TimedScan.loopCall_value
#print axioms Leftmost.TimedScan.loopCall_work
#print axioms Leftmost.TimedScan.solve_value
#print axioms Leftmost.TimedScan.solve_work
#print axioms Leftmost.TimedScan.matcher_fits
#print axioms Leftmost.TimedScan.pause_fits
#print axioms Leftmost.TimedScan.two_stream_fits
#print axioms Leftmost.TimedScan.candidates_fit
#print axioms Leftmost.TimedScan.offsets_fit
#print axioms Leftmost.TimedScan.refresh_fits
#print axioms Leftmost.TimedScan.step_fits
#print axioms Leftmost.TimedScan.scan_fits
#print axioms Leftmost.TimedScan.solve_space
#print axioms Leftmost.TimedScan.seek_fits
#print axioms Leftmost.TimedScan.cell_fits
#print axioms Leftmost.TimedScan.block_fits
#print axioms Leftmost.TimedScan.local_requests
#print axioms Leftmost.TimedScan.period_space
#print axioms Leftmost.TimedScan.longest_space
#print axioms Leftmost.TimedScan.local_space
#print axioms Leftmost.TimedScan.primitive_space
#print axioms Leftmost.TimedScan.matching_space
#print axioms Leftmost.TimedScan.extension_space
#print axioms Leftmost.TimedScan.grid_space
#print axioms Leftmost.TimedScan.read_space
#print axioms Leftmost.TimedScan.rank_space
#print axioms Leftmost.TimedScan.source_space
#print axioms Leftmost.TimedScan.jump_space
#print axioms Leftmost.TimedScan.push_space
#print axioms Leftmost.TimedScan.install_space
#print axioms Leftmost.TimedScan.step_buffers
#print axioms Leftmost.TimedScan.scan_buffers

-- Complete executions
#print axioms Leftmost.Problem.follows
#print axioms Leftmost.TimedScan.solve_correct
#print axioms Leftmost.TimedScan.solve_same
#print axioms Leftmost.findCut_correct
#print axioms Leftmost.main_result

-- Kernel regressions
#print axioms Leftmost.Examples.endpoints
#print axioms Leftmost.Examples.two_critical
#print axioms Leftmost.Examples.threshold_example
#print axioms Leftmost.Examples.sample_trace
#print axioms Leftmost.Examples.sample_pop
#print axioms Leftmost.Examples.sample_hit
#print axioms Leftmost.PrimitiveExamples.intersection
#print axioms Leftmost.PrimitiveExamples.block_maximum
#print axioms Leftmost.PrimitiveExamples.four_cases
#print axioms Leftmost.PrimitiveExamples.threshold
#print axioms Leftmost.PrimitiveExamples.displaced
#print axioms Leftmost.PrimitiveExamples.stripped_pattern
#print axioms Leftmost.findCut_examples
