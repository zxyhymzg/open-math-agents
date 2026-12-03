import OMAReductions.R_Erdos663_erdos_663_R1_H2_R1

/-! Taking logarithms preserves the prime witness and the threshold in the exponential bound for Erdős 663. -/

-- Credit: @zxyhymzg

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R1_H2_R1.H1 := by
  intro h k hk m hm
  obtain ⟨N, hN⟩ := h k hk m hm
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨q, hq, havoid, hbound⟩ := hN n hn
  refine ⟨q, hq, havoid, ?_⟩
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog := Real.log_lt_log (Real.exp_pos _) hbound
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  calc
    (q : ℝ) < (((m : ℝ) + 1) * Real.log n) / m := by
      apply (lt_div_iff₀ hm_pos).2
      simpa [mul_comm] using hlog
    _ = (1 + 1 / (m : ℝ)) * Real.log n := by
      field_simp [ne_of_gt hm_pos]

