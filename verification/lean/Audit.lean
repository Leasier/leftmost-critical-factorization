import Main
import Factorization
import Provenance
import Examples
import PrimitiveExamples
import StandaloneLocal
import TwoStreamFold
import RAMFinal

/-!
# Public theorems and machine entry points by module

Run `python3 check.py --independent` to replay the modules and check the
exported proofs with Lean and Nanoda. Add new public declarations under the
corresponding module below.
-/

-- Main.lean
#print axioms Leftmost.main_result
#print axioms Leftmost.findCut_spec

-- ReadOnly.lean
#print axioms Leftmost.TimedScan.solve_same
#print axioms Leftmost.findCut_correct
#print axioms Leftmost.findCut_examples

-- Leftmost.lean
#print axioms Leftmost.Period.localAt
#print axioms Leftmost.exists_early_critical
#print axioms Leftmost.exists_period
#print axioms Leftmost.exists_local
#print axioms Leftmost.exists_leftmost
#print axioms Leftmost.exists_longestRepeat
#print axioms Leftmost.Local.later
#print axioms Leftmost.Repeated.not_critical
#print axioms Leftmost.period_one
#print axioms Leftmost.internal_before
#print axioms Leftmost.leftmost_characterization
#print axioms Leftmost.leftmost

-- Geometry.lean
#print axioms Leftmost.Least.unique
#print axioms Leftmost.seek_spec
#print axioms Leftmost.seek_le
#print axioms Leftmost.seek_least
#print axioms Leftmost.lastWhere_spec
#print axioms Leftmost.globalPeriod_spec
#print axioms Leftmost.mu_spec
#print axioms Leftmost.repeatLength_spec
#print axioms Leftmost.unbordered_left
#print axioms Leftmost.unbordered_right
#print axioms Leftmost.Unbordered.least
#print axioms Leftmost.Unbordered.leastPeriod
#print axioms Leftmost.Run.localAt
#print axioms Leftmost.gap
#print axioms Leftmost.Local.restrict
#print axioms Leftmost.Local.embed
#print axioms Leftmost.Unbordered.barrier
#print axioms Leftmost.crossing
#print axioms Leftmost.containment
#print axioms Leftmost.Event.localAt
#print axioms Leftmost.Event.unique

-- Factorization.lean
#print axioms Leftmost.Critical.interior
#print axioms Leftmost.Critical.next
#print axioms Leftmost.critical_window
#print axioms Leftmost.end_cut_example

-- Equality.lean
#print axioms Leftmost.SamePattern.period
#print axioms Leftmost.SamePattern.localPeriod
#print axioms Leftmost.SamePattern.repeated
#print axioms Leftmost.SamePattern.critical
#print axioms Leftmost.SamePattern.leftmost
#print axioms Leftmost.SamePattern.globalPeriod
#print axioms Leftmost.SamePattern.repeatLength
#print axioms Leftmost.SamePattern.mu
#print axioms Leftmost.SamePattern.extend
#print axioms Leftmost.SamePattern.reach

-- Threshold.lean
#print axioms Leftmost.extension
#print axioms Leftmost.event_of_large
#print axioms Leftmost.Event.last_square
#print axioms Leftmost.Event.last_unbordered
#print axioms Leftmost.Event.threshold
#print axioms Leftmost.Threshold.strict_double
#print axioms Leftmost.Threshold.first
#print axioms Leftmost.exists_threshold

-- Terminal.lean
#print axioms Leftmost.Period.reverse
#print axioms Leftmost.Local.reverse
#print axioms Leftmost.exists_late_critical
#print axioms Leftmost.cycle_step
#print axioms Leftmost.primitive_iff
#print axioms Leftmost.Event.copies
#print axioms Leftmost.Copies.eq
#print axioms Leftmost.Copies.restrict
#print axioms Leftmost.Copies.embed
#print axioms Leftmost.Threshold.primitive
#print axioms Leftmost.Primitive.first
#print axioms Leftmost.intrinsic_spec
#print axioms Leftmost.terminal_threshold
#print axioms Leftmost.Threshold.intrinsic_eq
#print axioms Leftmost.Threshold.transfer

-- Template.lean
#print axioms Leftmost.target_spec
#print axioms Leftmost.Template.translate_mod
#print axioms Leftmost.Template.phase_unique
#print axioms Leftmost.eq_target
#print axioms Leftmost.target_grid
#print axioms Leftmost.Template.phase_block
#print axioms Leftmost.Template.strict_double
#print axioms Leftmost.Template.periodic_endpoints
#print axioms Leftmost.Template.long_runs
#print axioms Leftmost.Template.periodic_square
#print axioms Leftmost.Template.short_square
#print axioms Leftmost.target_block

-- NearDoubling.lean
#print axioms Leftmost.target_sound
#print axioms Leftmost.near_strict
#print axioms Leftmost.near_small
#print axioms Leftmost.reuse_phase
#print axioms Leftmost.near_reuse
#print axioms Leftmost.NearReuse.unique_visit

-- Occurrences.lean
#print axioms Leftmost.Window.overlap
#print axioms Leftmost.Window.reflected
#print axioms Leftmost.Window.short_window

-- Window.lean
#print axioms Leftmost.Window.Valid.unique
#print axioms Leftmost.Window.firstHit_spec
#print axioms Leftmost.Window.lastHit_spec
#print axioms Leftmost.Window.summarize_spec
#print axioms Leftmost.Window.Span.periods
#print axioms Leftmost.Window.leftEnd_spec
#print axioms Leftmost.Window.rightEnd_spec
#print axioms Leftmost.Window.extend_period

-- Candidates.lean
#print axioms Leftmost.Window.endpoint_difference
#print axioms Leftmost.Window.offsets_length
#print axioms Leftmost.Window.offsets_complete
#print axioms Leftmost.Window.anchor_length
#print axioms Leftmost.Window.anchor_complete
#print axioms Leftmost.Window.anchor_exists
#print axioms Leftmost.Window.final_copy
#print axioms Leftmost.candidates_length
#print axioms Leftmost.candidates_complete

-- CandidateWork.lean
#print axioms Leftmost.PrimitiveOps.testSame_spec
#print axioms Leftmost.PrimitiveOps.candidateList_eq
#print axioms Leftmost.PrimitiveOps.candidateList_work

-- CandidateSpace.lean
#print axioms Leftmost.TimedScan.anchor_fits
#print axioms Leftmost.TimedScan.cell_fits

-- Packing.lean
#print axioms Leftmost.recoverCell_spec
#print axioms Leftmost.recoverCell_pending
#print axioms Leftmost.quantum_pos
#print axioms Leftmost.units_lt
#print axioms Leftmost.rounded_spec
#print axioms Leftmost.scale_pos
#print axioms Leftmost.width_pos
#print axioms Leftmost.scale_le
#print axioms Leftmost.lt_twice_scale
#print axioms Leftmost.bandScale_pos
#print axioms Leftmost.bandWidth_pos
#print axioms Leftmost.bandScale_le_eight_width
#print axioms Leftmost.twice_bandWidth_le
#print axioms Leftmost.bandHi_le
#print axioms Leftmost.bucket_offset_lt
#print axioms Leftmost.bucket_lt
#print axioms Leftmost.bucket_div
#print axioms Leftmost.bucket_mod
#print axioms Leftmost.bandScale_bucket
#print axioms Leftmost.bandWidth_bucket
#print axioms Leftmost.bucket_mem
#print axioms Leftmost.bucket_eq_of_mem
#print axioms Leftmost.log2_mono
#print axioms Leftmost.bucket_mono
#print axioms Leftmost.bucket_lt_of_double
#print axioms Leftmost.target_delta_le
#print axioms Leftmost.Slot.encode_lt
#print axioms Leftmost.Slot.decode_encode
#print axioms Leftmost.Slot.empty_valid
#print axioms Leftmost.Slot.empty_encode
#print axioms Leftmost.Slot.decode_zero
#print axioms Leftmost.pack_lt
#print axioms Leftmost.readSlot_pack
#print axioms Leftmost.writeSlot_pack
#print axioms Leftmost.writeSlot_spec
#print axioms Leftmost.bucket_lt_capacity
#print axioms Leftmost.pack_space
#print axioms Leftmost.packLoop_eq
#print axioms Leftmost.readSlot_refresh
#print axioms Leftmost.readSlot_writeSlot
#print axioms Leftmost.writeSlot_lt
#print axioms Leftmost.refresh_lt

-- Certificates.lean
#print axioms Leftmost.rankOf_spec
#print axioms Leftmost.Event.ranked

-- Pending.lean
#print axioms Leftmost.record_valid
#print axioms Leftmost.Threshold.unpack
#print axioms Leftmost.Threshold.before
#print axioms Leftmost.Threshold.due
#print axioms Leftmost.PendingOK.bits
#print axioms Leftmost.PendingOK.witness
#print axioms Leftmost.pick_some
#print axioms Leftmost.pick_none
#print axioms Leftmost.nearEntry_iff
#print axioms Leftmost.PendingOK.source_sound
#print axioms Leftmost.PendingOK.select

-- TargetAvailability.lean
#print axioms Leftmost.jump_one
#print axioms Leftmost.jump_pos
#print axioms Leftmost.sound_none
#print axioms Leftmost.SoundTarget.safe
#print axioms Leftmost.SoundTarget.move
#print axioms Leftmost.makeTarget_sound
#print axioms Leftmost.makeTarget_live
#print axioms Leftmost.LiveTarget.move
#print axioms Leftmost.near_no_overwrite
#print axioms Leftmost.LiveTarget.hit
#print axioms Leftmost.LiveTarget.residual

-- Transition.lean
#print axioms Leftmost.Problem.positive
#print axioms Leftmost.Problem.answer
#print axioms Leftmost.Problem.range
#print axioms Leftmost.Problem.before
#print axioms Leftmost.Records.valid
#print axioms Leftmost.Problem.advance
#print axioms Leftmost.Advance.not_past
#print axioms Leftmost.Advance.survives
#print axioms Leftmost.updated_high
#print axioms Leftmost.updated_push
#print axioms Leftmost.PendingOK.update
#print axioms Leftmost.Records.update
#print axioms Leftmost.updated_outside
#print axioms Leftmost.read_outside
#print axioms Leftmost.initial_valid
#print axioms Leftmost.step_refines
#print axioms Leftmost.step_correct

-- PackedScan.lean
#print axioms Leftmost.loop_correct
#print axioms Leftmost.Problem.result
#print axioms Leftmost.leftmostCut_correct
#print axioms Leftmost.leftmostCut_same
#print axioms Leftmost.step_history
#print axioms Leftmost.skip_history
#print axioms Leftmost.initial_history
#print axioms Leftmost.Problem.invariant
#print axioms Leftmost.Problem.visit_step
#print axioms Leftmost.Problem.visit_records
#print axioms Leftmost.Problem.history_mono
#print axioms Leftmost.Problem.moves
#print axioms Leftmost.Problem.after
#print axioms Leftmost.weight_pos
#print axioms Leftmost.weight_eq
#print axioms Leftmost.weight_le
#print axioms Leftmost.Problem.weight_bound
#print axioms Leftmost.Problem.active

-- Provenance.lean
#print axioms Leftmost.Problem.pending_origin
#print axioms Leftmost.PendingOrigin.exact
#print axioms Leftmost.PendingOrigin.due
#print axioms Leftmost.Problem.source_origin
#print axioms Leftmost.Problem.saved_step
#print axioms Leftmost.Problem.target_origin
#print axioms Leftmost.Generated.block
#print axioms Leftmost.Generated.intrinsic_eq
#print axioms Leftmost.TargetOrigin.exact
#print axioms Leftmost.TargetOrigin.rounding
#print axioms Leftmost.TargetOrigin.unique_hit
#print axioms Leftmost.Problem.jump_residual
#print axioms Leftmost.Problem.provenance

-- Trace.lean
#print axioms Leftmost.Problem.past_endpoint
#print axioms Leftmost.Problem.threshold_le
#print axioms Leftmost.Problem.pending_until
#print axioms Leftmost.Problem.threshold_visited
#print axioms Leftmost.Problem.double
#print axioms Leftmost.Problem.select
#print axioms Leftmost.saved_move
#print axioms Leftmost.Problem.target_until
#print axioms Leftmost.Problem.short_tail
#print axioms Leftmost.Problem.trace
#print axioms Leftmost.Problem.linear

-- Amortized.lean
#print axioms Leftmost.Amortized.total_mono
#print axioms Leftmost.Amortized.short_count
#print axioms Leftmost.Amortized.Trace.residual
#print axioms Leftmost.Amortized.Trace.budget
#print axioms Leftmost.Amortized.Trace.linear

-- Resources.lean
#print axioms Leftmost.Amortized.dyadic_spacing
#print axioms Leftmost.Amortized.same_cell
#print axioms Leftmost.Amortized.changed_iff
#print axioms Leftmost.Amortized.unchanged_band
#print axioms Leftmost.Amortized.changes_le_scales
#print axioms Leftmost.Amortized.potential_le
#print axioms Leftmost.Amortized.changes_le
#print axioms Leftmost.Amortized.Moves.telescope
#print axioms Leftmost.Amortized.Moves.grid
#print axioms Leftmost.Amortized.Moves.distance
#print axioms Leftmost.Amortized.band_sum
#print axioms Leftmost.Amortized.pending_span
#print axioms Leftmost.Amortized.bucket_count
#print axioms Leftmost.Amortized.stepUnits_le
#print axioms Leftmost.Amortized.Trace.work_le
#print axioms Leftmost.Amortized.Trace.fullUnits_le
#print axioms Leftmost.Amortized.Trace.linear_cost

-- Matching.lean
#print axioms Leftmost.PrimitiveOps.Matcher.unique
#print axioms Leftmost.PrimitiveOps.contains_spec
#print axioms Leftmost.PrimitiveOps.bestHit_spec

-- MatchBounds.lean
#print axioms Leftmost.PrimitiveOps.RequestFits.high
#print axioms Leftmost.PrimitiveOps.RequestFits.indices
#print axioms Leftmost.PrimitiveOps.RequestFits.hit_iff
#print axioms Leftmost.PrimitiveOps.RequestFits.call_eq
#print axioms Leftmost.PrimitiveOps.candidate_request
#print axioms Leftmost.PrimitiveOps.block_request
#print axioms Leftmost.PrimitiveOps.stream_requests
#print axioms Leftmost.PrimitiveOps.border_requests
#print axioms Leftmost.PrimitiveOps.internal_requests
#print axioms Leftmost.PrimitiveOps.left_request
#print axioms Leftmost.PrimitiveOps.right_request

-- MatchStream.lean
#print axioms Leftmost.PrimitiveOps.SortedStream.valid
#print axioms Leftmost.PrimitiveOps.SortedStream.pause
#print axioms Leftmost.PrimitiveOps.SortedStream.resume
#print axioms Leftmost.PrimitiveOps.SortedStream.length_le
#print axioms Leftmost.PrimitiveOps.SortedStream.work_le

-- GSPeriods.lean
#print axioms Leftmost.GS.Band.sub
#print axioms Leftmost.GS.Band.copy
#print axioms Leftmost.GS.Band.transfer
#print axioms Leftmost.GS.Band.of_overlap
#print axioms Leftmost.GS.Band.of_copy
#print axioms Leftmost.GS.Band.extend
#print axioms Leftmost.GS.First.triple
#print axioms Leftmost.GS.Clear.covers
#print axioms Leftmost.GS.Found.triple
#print axioms Leftmost.GS.safe

-- GSPath.lean
#print axioms Leftmost.GS.First.strip_size
#print axioms Leftmost.GS.First.batch
#print axioms Leftmost.GS.Path.start
#print axioms Leftmost.GS.Path.recap
#print axioms Leftmost.GS.Path.bound
#print axioms Leftmost.GS.Ready.size
#print axioms Leftmost.GS.Ready.short
#print axioms Leftmost.GS.Ready.next

-- GSSearch.lean
#print axioms Leftmost.GS.common_spec
#print axioms Leftmost.GS.Power.copy
#print axioms Leftmost.GS.roots_spec

-- GSParse.lean
#print axioms Leftmost.GS.front_spec
#print axioms Leftmost.GS.parse_spec

-- GSScan.lean
#print axioms Leftmost.GS.Prepared.prefix_bound
#print axioms Leftmost.GS.advance_spec
#print axioms Leftmost.GS.stream_spec
#print axioms Leftmost.GS.probe_refinement

-- GSBounds.lean
#print axioms Leftmost.GS.Reach.addresses
#print axioms Leftmost.GS.Reach.reads
#print axioms Leftmost.GS.Reach.storage

-- Probe.lean
#print axioms Leftmost.PrimitiveOps.probe_spec
#print axioms Leftmost.PrimitiveOps.probe_eq
#print axioms Leftmost.PrimitiveOps.probe_covers
#print axioms Leftmost.PrimitiveOps.probe_work

-- PeriodSearch.lean
#print axioms Leftmost.PrimitiveOps.two_pieces
#print axioms Leftmost.PrimitiveOps.twoStream_spec
#print axioms Leftmost.PrimitiveOps.twoStream_work
#print axioms Leftmost.PrimitiveOps.borderStep_bounds
#print axioms Leftmost.PrimitiveOps.period_border
#print axioms Leftmost.PrimitiveOps.period_spec
#print axioms Leftmost.PrimitiveOps.period_work
#print axioms Leftmost.PrimitiveOps.period_eq

-- TwoStreamFold.lean
#print axioms Leftmost.PrimitiveOps.twoStreamFold_spec
#print axioms Leftmost.PrimitiveOps.twoStreamFold_work
#print axioms Leftmost.PrimitiveOps.twoStreamFold_space
#print axioms Leftmost.PrimitiveOps.twoStreamFold_example

-- BlockMax.lean
#print axioms Leftmost.PrimitiveOps.Matched.prefix
#print axioms Leftmost.PrimitiveOps.hit_iff
#print axioms Leftmost.PrimitiveOps.blockMax_spec
#print axioms Leftmost.PrimitiveOps.blockMax_work

-- Longest.lean
#print axioms Leftmost.PrimitiveOps.longest_spec
#print axioms Leftmost.PrimitiveOps.longest_work
#print axioms Leftmost.PrimitiveOps.longest_eq

-- LocalSearch.lean
#print axioms Leftmost.PrimitiveOps.internal_iff
#print axioms Leftmost.PrimitiveOps.left_iff
#print axioms Leftmost.PrimitiveOps.right_iff
#print axioms Leftmost.PrimitiveOps.both_iff
#print axioms Leftmost.PrimitiveOps.localStep_lower
#print axioms Leftmost.PrimitiveOps.localStep_bounds
#print axioms Leftmost.PrimitiveOps.localPeriod_eq
#print axioms Leftmost.PrimitiveOps.localPeriod_spec
#print axioms Leftmost.PrimitiveOps.localPeriod_work

-- StandaloneLocal.lean
#print axioms Leftmost.PrimitiveOps.localStep_sentinel
#print axioms Leftmost.PrimitiveOps.standaloneLocal_correct

-- FetchWork.lean
#print axioms Leftmost.TimedScan.cells_value
#print axioms Leftmost.TimedScan.cells_work
#print axioms Leftmost.TimedScan.readPair_value
#print axioms Leftmost.TimedScan.readPair_work
#print axioms Leftmost.TimedScan.rankCall_value
#print axioms Leftmost.TimedScan.rankCall_work
#print axioms Leftmost.TimedScan.nearCall_value
#print axioms Leftmost.TimedScan.nearCall_work
#print axioms Leftmost.TimedScan.pickLoop_value
#print axioms Leftmost.TimedScan.pickLoop_work
#print axioms Leftmost.TimedScan.sourceCall_value
#print axioms Leftmost.TimedScan.sourceCall_work
#print axioms Leftmost.TimedScan.extendLoop_spec
#print axioms Leftmost.TimedScan.extensionCall_value
#print axioms Leftmost.TimedScan.extensionCall_work

-- ScanWork.lean
#print axioms Leftmost.TimedScan.jumpCall_value
#print axioms Leftmost.TimedScan.jumpCall_work
#print axioms Leftmost.TimedScan.pushCall_value
#print axioms Leftmost.TimedScan.pushCall_work
#print axioms Leftmost.TimedScan.installCall_value
#print axioms Leftmost.TimedScan.installCall_work
#print axioms Leftmost.TimedScan.gridLoop_spec
#print axioms Leftmost.TimedScan.stepCall_value
#print axioms Leftmost.TimedScan.stepCall_work

-- LoopWork.lean
#print axioms Leftmost.TimedScan.loopCall_succ
#print axioms Leftmost.TimedScan.loopCall_value
#print axioms Leftmost.TimedScan.Follows.cut
#print axioms Leftmost.TimedScan.loopCall_work

-- Solve.lean
#print axioms Leftmost.TimedScan.startCall_value
#print axioms Leftmost.TimedScan.startCall_work
#print axioms Leftmost.TimedScan.solve_value
#print axioms Leftmost.TimedScan.solve_units
#print axioms Leftmost.TimedScan.solve_work

-- Execution.lean
#print axioms Leftmost.history_stable
#print axioms Leftmost.Problem.follows_from
#print axioms Leftmost.Problem.follows
#print axioms Leftmost.TimedScan.solve_correct

-- Workspace.lean
#print axioms Leftmost.TimedScan.matcher_fits
#print axioms Leftmost.TimedScan.pause_fits
#print axioms Leftmost.TimedScan.two_stream_fits
#print axioms Leftmost.TimedScan.offset_fits
#print axioms Leftmost.TimedScan.step_fits
#print axioms Leftmost.TimedScan.scan_fits
#print axioms Leftmost.TimedScan.solve_space

-- Scratch.lean
#print axioms Leftmost.TimedScan.index_fits
#print axioms Leftmost.TimedScan.scaled_fits
#print axioms Leftmost.TimedScan.summary_fits
#print axioms Leftmost.TimedScan.candidates_fit
#print axioms Leftmost.TimedScan.cells_fit
#print axioms Leftmost.TimedScan.offsets_fit
#print axioms Leftmost.TimedScan.packLoop_fits
#print axioms Leftmost.TimedScan.table_fits
#print axioms Leftmost.TimedScan.refresh_fits

-- CallSpace.lean
#print axioms Leftmost.TimedScan.seek_fits
#print axioms Leftmost.TimedScan.anchor_scan_fits
#print axioms Leftmost.TimedScan.direct_fits
#print axioms Leftmost.TimedScan.right_scan_fits
#print axioms Leftmost.TimedScan.left_scan_fits
#print axioms Leftmost.TimedScan.query_fits
#print axioms Leftmost.TimedScan.anchor_query_fits
#print axioms Leftmost.TimedScan.block_query_fits
#print axioms Leftmost.TimedScan.block_fits
#print axioms Leftmost.TimedScan.pieces_fit
#print axioms Leftmost.TimedScan.local_requests

-- ScanBuffers.lean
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

-- PrimitiveSpace.lean
#print axioms Leftmost.TimedScan.period_space
#print axioms Leftmost.TimedScan.longest_space
#print axioms Leftmost.TimedScan.local_space
#print axioms Leftmost.TimedScan.primitive_space

-- QuerySpace.lean
#print axioms Leftmost.TimedScan.QueryFits.storage
#print axioms Leftmost.TimedScan.QueryFits.reads
#print axioms Leftmost.TimedScan.QueryFits.normalization
#print axioms Leftmost.TimedScan.matching_space

-- Examples.lean
#print axioms Leftmost.Examples.endpoints
#print axioms Leftmost.Examples.two_critical
#print axioms Leftmost.Examples.threshold_example
#print axioms Leftmost.Examples.ordinary_skip
#print axioms Leftmost.Examples.sample_trace
#print axioms Leftmost.Examples.sample_pop
#print axioms Leftmost.Examples.sample_hit

-- PrimitiveExamples.lean
#print axioms Leftmost.PrimitiveExamples.intersection
#print axioms Leftmost.PrimitiveExamples.block_maximum
#print axioms Leftmost.PrimitiveExamples.full_block
#print axioms Leftmost.PrimitiveExamples.equal_offsets
#print axioms Leftmost.PrimitiveExamples.four_cases
#print axioms Leftmost.PrimitiveExamples.threshold
#print axioms Leftmost.PrimitiveExamples.displaced
#print axioms Leftmost.PrimitiveExamples.stripped_pattern

-- RAM modules

-- RAMModel.lean
#print axioms Leftmost.RAM.Fits.mono
#print axioms Leftmost.RAM.Bound.mono
#print axioms Leftmost.RAM.Bound.tail
#print axioms Leftmost.RAM.Eval.bounds
#print axioms Leftmost.RAM.Eval.mono

-- RAMTools.lean
#print axioms Leftmost.RAM.Fits.down
#print axioms Leftmost.RAM.Fits.lit
#print axioms Leftmost.RAM.Fits.add
#print axioms Leftmost.RAM.Fits.mul
#print axioms Leftmost.RAM.Bound.append
#print axioms Leftmost.RAM.Bound.one
#print axioms Leftmost.RAM.Bound.cons
#print axioms Leftmost.RAM.Bound.nil
#print axioms Leftmost.RAM.Bound.take
#print axioms Leftmost.RAM.Bound.drop
#print axioms Leftmost.RAM.Bound.head
#print axioms Leftmost.RAM.Shape.bound

-- RAMScale.lean
#print axioms Leftmost.RAM.Fits.size

-- RAMLookup.lean
#print axioms Leftmost.RAM.optionalPair_length
#print axioms Leftmost.RAM.optionalRank_length

-- RAMSource.lean
#print axioms Leftmost.RAM.Search.law
#print axioms Leftmost.RAM.Search.scale_le_size

-- RAMTransition.lean
#print axioms Leftmost.RAM.Fits.table
#print axioms Leftmost.RAM.Move.Valid.room
#print axioms Leftmost.RAM.Move.Valid.weight
#print axioms Leftmost.RAM.Move.Valid.bits
#print axioms Leftmost.RAM.Move.Valid.ends
#print axioms Leftmost.RAM.Move.Valid.refresh
#print axioms Leftmost.RAM.Move.cost_left
#print axioms Leftmost.RAM.Move.cost_size
#print axioms Leftmost.RAM.Move.cost_grid
#print axioms Leftmost.RAM.Move.cost_weight

-- RAMScan.lean
#print axioms Leftmost.RAM.Scan.Valid.cut
#print axioms Leftmost.RAM.Scan.Valid.transition
#print axioms Leftmost.RAM.Scan.Valid.stop
#print axioms Leftmost.RAM.Scan.Valid.more
#print axioms Leftmost.RAM.Scan.law
#print axioms Leftmost.RAM.Scan.Valid.budget
#print axioms Leftmost.RAM.Scan.Valid.local_work

-- RAMGSLoops.lean
#print axioms Leftmost.RAM.GSImpl.ValidFrame.bound
#print axioms Leftmost.RAM.GSImpl.Cmp.work
#print axioms Leftmost.RAM.GSImpl.Cmp.law
#print axioms Leftmost.RAM.GSImpl.Root.work
#print axioms Leftmost.RAM.GSImpl.Root.law

-- RAMGSStream.lean
#print axioms Leftmost.RAM.GSImpl.Prep.work
#print axioms Leftmost.RAM.GSImpl.Prep.law
#print axioms Leftmost.RAM.GSImpl.Scan.work
#print axioms Leftmost.RAM.GSImpl.Scan.law

-- RAMGSSearch.lean
#print axioms Leftmost.RAM.GSImpl.Root.test_ready

-- RAMGSParse.lean
#print axioms Leftmost.RAM.GSImpl.Prep.live
#print axioms Leftmost.RAM.GSImpl.Prep.first_le
#print axioms Leftmost.RAM.GSImpl.Prep.second_ready
#print axioms Leftmost.RAM.GSImpl.Prep.second_le

-- RAMGSScan.lean
#print axioms Leftmost.RAM.GSImpl.Scan.live
#print axioms Leftmost.RAM.GSImpl.Scan.right_le
#print axioms Leftmost.RAM.GSImpl.Scan.left_le

-- RAMGS.lean
#print axioms Leftmost.RAM.GSImpl.covers
#print axioms Leftmost.RAM.probe_impl

-- RAMQueryCost.lean
#print axioms Leftmost.RAM.period_next
#print axioms Leftmost.RAM.prefix_next
#print axioms Leftmost.RAM.local_next

-- RAMQueryLaws.lean
#print axioms Leftmost.RAM.Query.Border.law
#print axioms Leftmost.RAM.Query.Prefix.law
#print axioms Leftmost.RAM.Query.LocalSearch.law

-- RAMQuerySeekLaw.lean
#print axioms Leftmost.RAM.Seek.law

-- RAMQuerySummary.lean
#print axioms Leftmost.RAM.Query.summary_length

-- RAMQueryPeriod.lean
#print axioms Leftmost.RAM.period_impl

-- RAMQueryLongest.lean
#print axioms Leftmost.RAM.longest_impl

-- RAMQueryLocal.lean
#print axioms Leftmost.RAM.localPeriod_impl

-- RAMCandidateLookup.lean
#print axioms Leftmost.RAM.readPair_impl
#print axioms Leftmost.RAM.rankCall_impl

-- RAMCandidateGrid.lean
#print axioms Leftmost.RAM.Candidate.Grid.complete_grid
#print axioms Leftmost.RAM.Candidate.Grid.cap_eq
#print axioms Leftmost.RAM.Candidate.Grid.pairs_length
#print axioms Leftmost.RAM.Candidate.Grid.cells_data

-- RAMCandidate.lean
#print axioms Leftmost.RAM.cells_impl

-- RAMPackGrid.lean
#print axioms Leftmost.RAM.Grid.law
#print axioms Leftmost.RAM.grid_impl

-- RAMPack.lean
#print axioms Leftmost.RAM.Pass.high
#print axioms Leftmost.RAM.Pass.grow
#print axioms Leftmost.RAM.Pass.law
#print axioms Leftmost.RAM.refresh_impl

-- RAMSolve.lean
#print axioms Leftmost.RAM.scan_impl
#print axioms Leftmost.RAM.Solver.valid
#print axioms Leftmost.RAM.Solver.impl
#print axioms Leftmost.RAM.Solver.cut_impl

-- RAMMachine.lean
#print axioms Leftmost.RAM.Machine.word_fast
#print axioms Leftmost.RAM.Machine.Trace.trans
#print axioms Leftmost.RAM.Machine.Runs.trans
#print axioms Leftmost.RAM.Machine.Runs.mono
#print axioms Leftmost.RAM.Machine.Runs.pre
#print axioms Leftmost.RAM.Machine.Runs.one

-- RAMMachineMoves.lean
#print axioms Leftmost.RAM.Machine.idx_lt
#print axioms Leftmost.RAM.Machine.alu_eq
#print axioms Leftmost.RAM.Machine.empty_bound
#print axioms Leftmost.RAM.Machine.safe_start
#print axioms Leftmost.RAM.Machine.safe_finish
#print axioms Leftmost.RAM.Machine.copy_moves
#print axioms Leftmost.RAM.Machine.join_moves
#print axioms Leftmost.RAM.Machine.prim_moves

-- RAMMachineSim.lean
#print axioms Leftmost.RAM.Machine.Inside.here
#print axioms Leftmost.RAM.Machine.Inside.child
#print axioms Leftmost.RAM.Machine.Stack.push
#print axioms Leftmost.RAM.Machine.Stack.call
#print axioms Leftmost.RAM.Machine.simulate

-- RAMMachineBounds.lean
#print axioms Leftmost.RAM.Machine.Trace.run_eq
#print axioms Leftmost.RAM.Machine.Trace.all
#print axioms Leftmost.RAM.Machine.labels_length
#print axioms Leftmost.RAM.Machine.Safe.live_le
#print axioms Leftmost.RAM.Machine.static_fits
#print axioms Leftmost.RAM.Machine.Safe.stored
#print axioms Leftmost.RAM.Machine.Halts.mono
#print axioms Leftmost.RAM.Machine.Halts.unique
#print axioms Leftmost.RAM.Machine.execute
#print axioms Leftmost.RAM.Machine.compile

-- RAMMachineBridge.lean
#print axioms Leftmost.RAM.Can.machine
#print axioms Leftmost.RAM.Impl.machine
#print axioms Leftmost.RAM.Tape.ofWord_eq
#print axioms Leftmost.RAM.letterEq_agree

-- RAMResult.lean
#print axioms Leftmost.RAM.Solver.program
#print axioms Leftmost.RAM.Solver.cutProgram
#print axioms Leftmost.RAM.Solver.machine
#print axioms Leftmost.RAM.Solver.output
#print axioms Leftmost.run_program
#print axioms Leftmost.machine_result
#print axioms Leftmost.findCut_machine

-- RAMVM.lean
#print axioms Leftmost.RAM.VM.read_write
#print axioms Leftmost.RAM.VM.read_other
#print axioms Leftmost.RAM.VM.Instr.exec
#print axioms Leftmost.RAM.VM.At.left
#print axioms Leftmost.RAM.VM.At.right
#print axioms Leftmost.RAM.VM.At.head
#print axioms Leftmost.RAM.VM.At.tail
#print axioms Leftmost.RAM.VM.Path.run_eq
#print axioms Leftmost.RAM.VM.Path.trans
#print axioms Leftmost.RAM.VM.Runs.refl
#print axioms Leftmost.RAM.VM.Runs.mono
#print axioms Leftmost.RAM.VM.Runs.one
#print axioms Leftmost.RAM.VM.Runs.trans
#print axioms Leftmost.RAM.VM.Keeps.trans
#print axioms Leftmost.RAM.VM.Keeps.mono
#print axioms Leftmost.RAM.VM.Tuple.keep

-- RAMVMBin.lean
#print axioms Leftmost.RAM.VM.operands_run
#print axioms Leftmost.RAM.VM.single
#print axioms Leftmost.RAM.VM.binary_run

-- RAMVMCopyLoop.lean
#print axioms Leftmost.RAM.VM.Forward.mov
#print axioms Leftmost.RAM.VM.Forward.add
#print axioms Leftmost.RAM.VM.Forward.sub
#print axioms Leftmost.RAM.VM.Forward.run_copy

-- RAMVMCopy.lean
#print axioms Leftmost.RAM.VM.clone_run
#print axioms Leftmost.RAM.VM.join_run
#print axioms Leftmost.RAM.VM.drop_run

-- RAMVMCode.lean
#print axioms Leftmost.RAM.VM.emit
#print axioms Leftmost.RAM.VM.regions_pos
#print axioms Leftmost.RAM.VM.room
#print axioms Leftmost.RAM.VM.Frame.trans
#print axioms Leftmost.RAM.VM.Frame.keeps
#print axioms Leftmost.RAM.VM.Block.mono
#print axioms Leftmost.RAM.VM.Block.seq
#print axioms Leftmost.RAM.VM.clear
#print axioms Leftmost.RAM.VM.moveTuple_run
#print axioms Leftmost.RAM.VM.prim_run

-- RAMVMControl.lean
#print axioms Leftmost.RAM.VM.project_run
#print axioms Leftmost.RAM.VM.projection_eval
#print axioms Leftmost.RAM.VM.pushWord_run
#print axioms Leftmost.RAM.VM.pair_run
#print axioms Leftmost.RAM.VM.select_run
#print axioms Leftmost.RAM.VM.branch_run
#print axioms Leftmost.RAM.VM.stop_run
#print axioms Leftmost.RAM.VM.more_run

-- RAMVMCompiler.lean
#print axioms Leftmost.RAM.VM.simulateAt
#print axioms Leftmost.RAM.VM.simulate
#print axioms Leftmost.RAM.VM.placed
#print axioms Leftmost.RAM.VM.stop
#print axioms Leftmost.RAM.VM.initial_tuple

-- RAMVMSafetyROM.lean
#print axioms Leftmost.RAM.VM.Arg.roundtrip
#print axioms Leftmost.RAM.VM.Dest.roundtrip
#print axioms Leftmost.RAM.VM.parseBin_eq
#print axioms Leftmost.RAM.VM.decode_encode
#print axioms Leftmost.RAM.VM.image_size
#print axioms Leftmost.RAM.VM.fetch_image
#print axioms Leftmost.RAM.VM.limit_le
#print axioms Leftmost.RAM.VM.Instr.fields
#print axioms Leftmost.RAM.VM.multiplier_ge
#print axioms Leftmost.RAM.VM.fits_static
#print axioms Leftmost.RAM.VM.fits_d

-- RAMVMSafetyFile.lean
#print axioms Leftmost.RAM.VM.fits_below
#print axioms Leftmost.RAM.VM.fits_zero
#print axioms Leftmost.RAM.VM.image_fits
#print axioms Leftmost.RAM.VM.ImageFits.low
#print axioms Leftmost.RAM.VM.ImageFits.high
#print axioms Leftmost.RAM.VM.ImageFits.code
#print axioms Leftmost.RAM.VM.ImageFits.fields
#print axioms Leftmost.RAM.VM.ImageFits.image
#print axioms Leftmost.RAM.VM.FileFits.read
#print axioms Leftmost.RAM.VM.FileFits.get
#print axioms Leftmost.RAM.VM.FileFits.write
#print axioms Leftmost.RAM.VM.FileFits.put
#print axioms Leftmost.RAM.VM.Instr.effects
#print axioms Leftmost.RAM.VM.Instr.operands
#print axioms Leftmost.RAM.VM.FileFits.value
#print axioms Leftmost.RAM.VM.FileFits.after
#print axioms Leftmost.RAM.VM.ImageFits.nextPC
#print axioms Leftmost.RAM.VM.FileFits.step

-- RAMVMSafetyAccess.lean
#print axioms Leftmost.RAM.VM.read_outside
#print axioms Leftmost.RAM.VM.write_outside
#print axioms Leftmost.RAM.VM.Instr.read_count
#print axioms Leftmost.RAM.VM.Instr.read_local
#print axioms Leftmost.RAM.VM.Instr.write_local
#print axioms Leftmost.RAM.VM.Instr.letter_bounds
#print axioms Leftmost.RAM.VM.Instr.letter_local
#print axioms Leftmost.RAM.VM.FileFits.source
#print axioms Leftmost.RAM.VM.FileFits.reads
#print axioms Leftmost.RAM.VM.FileFits.target

-- RAMVMSafetyStore.lean
#print axioms Leftmost.RAM.VM.layout_length
#print axioms Leftmost.RAM.VM.FileFits.registers
#print axioms Leftmost.RAM.VM.FileFits.temps
#print axioms Leftmost.RAM.VM.FileFits.layout
#print axioms Leftmost.RAM.VM.FileFits.stored

-- RAMVMSafety.lean
#print axioms Leftmost.RAM.VM.encodedStep_eq
#print axioms Leftmost.RAM.VM.encodedRun_eq
#print axioms Leftmost.RAM.VM.halts
#print axioms Leftmost.RAM.VM.Halts.mono
#print axioms Leftmost.RAM.VM.Tuple.unique
#print axioms Leftmost.RAM.VM.Halts.unique
#print axioms Leftmost.RAM.VM.Halts.encoded

-- RAMVMSize.lean
#print axioms Leftmost.RAM.VM.emit_length
#print axioms Leftmost.RAM.VM.regions_le
#print axioms Leftmost.RAM.VM.cells_le
#print axioms Leftmost.RAM.VM.emit_addresses

-- RAMVMRun.lean
#print axioms Leftmost.RAM.VM.compile
#print axioms Leftmost.RAM.VM.initial_fits
#print axioms Leftmost.RAM.VM.from_tuple
#print axioms Leftmost.RAM.VM.execute
#print axioms Leftmost.RAM.Can.word_ram

-- RAMVMSafetyALU.lean
#print axioms Leftmost.RAM.VM.Bits.unpack
#print axioms Leftmost.RAM.VM.Bits.satSub_eq
#print axioms Leftmost.RAM.VM.Bits.index_eq
#print axioms Leftmost.RAM.VM.Bits.alu_eq

-- RAMVMSafetyBitStep.lean
#print axioms Leftmost.RAM.VM.Bits.step
#print axioms Leftmost.RAM.VM.Bits.get_pack
#print axioms Leftmost.RAM.VM.Bits.write_pack
#print axioms Leftmost.RAM.VM.Bits.put_pack
#print axioms Leftmost.RAM.VM.Bits.exec_eq
#print axioms Leftmost.RAM.VM.Bits.step_eq

-- RAMVMSafetyBits.lean
#print axioms Leftmost.RAM.VM.Bits.run_eq
#print axioms Leftmost.RAM.VM.Bits.read_pack
#print axioms Leftmost.RAM.VM.Halts.bits

-- RAMFinal.lean
#print axioms Leftmost.RAM.Solver.executable
#print axioms Leftmost.RAM.Solver.cutExecutable
#print axioms Leftmost.RAM.Solver.compiled
#print axioms Leftmost.run_word_ram
#print axioms Leftmost.oracle_word_ram
#print axioms Leftmost.word_ram_result
#print axioms Leftmost.findCut_word_ram
