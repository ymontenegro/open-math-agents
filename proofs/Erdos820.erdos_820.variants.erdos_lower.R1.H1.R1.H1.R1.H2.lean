import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1

-- Step Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1
-- Credit: @ymontenegro
-- H2 := ∀ᶠ y : ℕ in atTop, (y : ℝ) ≤ 2 * ∑ p ∈ Nat.primesLE y, Real.log p

private lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hss_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hpow : (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
    calc
      (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hs0]
      _ = x := Real.sq_sqrt hx0
  have hlog : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) - 1 :=
    Real.log_le_sub_one_of_pos hss_pos
  linarith

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2 := by
  rw [OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2, Filter.eventually_atTop]
  refine ⟨10 ^ 8, fun y hy => ?_⟩
  have hyR : (10 ^ 8 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by linarith
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := by linarith
  have hθ_eq : Chebyshev.theta (y : ℝ) = ∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) :=
    Chebyshev.theta_eq_sum_primesLE_log y
  have hθ_ge : (y : ℝ) * Real.log 2 - Real.log ((y : ℝ) + 1) -
      2 * Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤ Chebyshev.theta (y : ℝ) :=
    Chebyshev.theta_ge y
  rw [← hθ_eq]
  have hs_ge : (10000 : ℝ) ≤ Real.sqrt (y : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hy0]
    linarith
  have hss_ge : (100 : ℝ) ≤ Real.sqrt (Real.sqrt (y : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
    linarith
  have hs_nonneg : 0 ≤ Real.sqrt (y : ℝ) := Real.sqrt_nonneg _
  have hss_nonneg : 0 ≤ Real.sqrt (Real.sqrt (y : ℝ)) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) = (y : ℝ) := Real.mul_self_sqrt hy0
  have hsq2 : Real.sqrt (Real.sqrt (y : ℝ)) * Real.sqrt (Real.sqrt (y : ℝ)) = Real.sqrt (y : ℝ) :=
    Real.mul_self_sqrt hs_nonneg
  have hcube : 100 * (Real.sqrt (y : ℝ) * Real.sqrt (Real.sqrt (y : ℝ))) ≤ (y : ℝ) := by
    calc
      100 * (Real.sqrt (y : ℝ) * Real.sqrt (Real.sqrt (y : ℝ)))
          ≤ Real.sqrt (Real.sqrt (y : ℝ)) * (Real.sqrt (y : ℝ) * Real.sqrt (Real.sqrt (y : ℝ))) :=
            mul_le_mul_of_nonneg_right hss_ge (mul_nonneg hs_nonneg hss_nonneg)
      _ = Real.sqrt (y : ℝ) * (Real.sqrt (Real.sqrt (y : ℝ)) * Real.sqrt (Real.sqrt (y : ℝ))) := by
            ring
      _ = Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) := by rw [hsq2]
      _ = (y : ℝ) := hsq1
  have hss_le : Real.sqrt (Real.sqrt (y : ℝ)) ≤ Real.sqrt (y : ℝ) * Real.sqrt (Real.sqrt (y : ℝ)) := by
    have hs1 : (1 : ℝ) ≤ Real.sqrt (y : ℝ) := by linarith
    nlinarith
  have hlog_y : Real.log (y : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (y : ℝ)) :=
    log_le_four_mul_sqrt_sqrt hy1
  have hlog_y1 : Real.log ((y : ℝ) + 1) ≤ Real.log 2 + Real.log (y : ℝ) := by
    calc
      Real.log ((y : ℝ) + 1) ≤ Real.log (2 * (y : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log (y : ℝ) :=
        Real.log_mul (by norm_num) (by linarith)
  have hmul : Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤
      4 * (Real.sqrt (y : ℝ) * Real.sqrt (Real.sqrt (y : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hlog_y hs_nonneg
    linarith
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
  nlinarith
