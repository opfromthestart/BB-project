import DLBAProofs.BB2Check
/-!
Chunked kernel checks for DP-005 `BB2`, part 3 of 3.
Each lemma: for fixed (e00, e01, e02), all 2187 completions satisfy `ok2`.
-/

namespace DLBAParity.Solved.BB2Check
open DLBAParity

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_none_none : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (none) (none) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_none_q0work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (none) (some (0, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_none_q0work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (none) (some (0, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_none_q0work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (none) (some (0, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_none_q0work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (none) (some (0, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_none_q1work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (none) (some (1, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_none_q1work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (none) (some (1, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_none_q1work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (none) (some (1, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_none_q1work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (none) (some (1, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0L_none : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .L)) (none) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0L_q0work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .L)) (some (0, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0L_q0work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .L)) (some (0, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0L_q0work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .L)) (some (0, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0L_q0work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .L)) (some (0, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0L_q1work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .L)) (some (1, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0L_q1work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .L)) (some (1, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0L_q1work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .L)) (some (1, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0L_q1work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .L)) (some (1, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0R_none : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .R)) (none) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0R_q0work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .R)) (some (0, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0R_q0work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .R)) (some (0, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0R_q0work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .R)) (some (0, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0R_q0work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .R)) (some (0, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0R_q1work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .R)) (some (1, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0R_q1work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .R)) (some (1, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0R_q1work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .R)) (some (1, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work0R_q1work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 0, .R)) (some (1, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1L_none : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .L)) (none) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1L_q0work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .L)) (some (0, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1L_q0work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .L)) (some (0, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1L_q0work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .L)) (some (0, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1L_q0work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .L)) (some (0, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1L_q1work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .L)) (some (1, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1L_q1work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .L)) (some (1, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1L_q1work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .L)) (some (1, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1L_q1work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .L)) (some (1, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1R_none : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .R)) (none) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1R_q0work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .R)) (some (0, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1R_q0work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .R)) (some (0, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1R_q0work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .R)) (some (0, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1R_q0work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .R)) (some (0, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1R_q1work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .R)) (some (1, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1R_q1work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .R)) (some (1, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1R_q1work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .R)) (some (1, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q0work1R_q1work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (0, .work 1, .R)) (some (1, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0L_none : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .L)) (none) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0L_q0work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .L)) (some (0, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0L_q0work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .L)) (some (0, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0L_q0work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .L)) (some (0, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0L_q0work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .L)) (some (0, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0L_q1work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .L)) (some (1, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0L_q1work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .L)) (some (1, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0L_q1work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .L)) (some (1, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0L_q1work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .L)) (some (1, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0R_none : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .R)) (none) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0R_q0work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .R)) (some (0, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0R_q0work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .R)) (some (0, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0R_q0work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .R)) (some (0, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0R_q0work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .R)) (some (0, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0R_q1work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .R)) (some (1, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0R_q1work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .R)) (some (1, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0R_q1work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .R)) (some (1, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work0R_q1work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 0, .R)) (some (1, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1L_none : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .L)) (none) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1L_q0work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .L)) (some (0, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1L_q0work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .L)) (some (0, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1L_q0work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .L)) (some (0, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1L_q0work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .L)) (some (0, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1L_q1work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .L)) (some (1, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1L_q1work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .L)) (some (1, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1L_q1work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .L)) (some (1, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1L_q1work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .L)) (some (1, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1R_none : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .R)) (none) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1R_q0work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .R)) (some (0, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1R_q0work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .R)) (some (0, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1R_q0work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .R)) (some (0, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1R_q0work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .R)) (some (0, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1R_q1work0L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .R)) (some (1, .work 0, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1R_q1work0R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .R)) (some (1, .work 0, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1R_q1work1L : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .R)) (some (1, .work 1, .L)) e03 e10 e11 e12 e13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem chunk_q1lendR_q1work1R_q1work1R : ∀ e03 ∈ optsRend, ∀ e10 ∈ optsLend, ∀ e11 ∈ optsWork, ∀ e12 ∈ optsWork, ∀ e13 ∈ optsRend,
    ok2 (some (1, .lend, .R)) (some (1, .work 1, .R)) (some (1, .work 1, .R)) e03 e10 e11 e12 e13 = true := by decide +kernel

end DLBAParity.Solved.BB2Check