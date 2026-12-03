import OMAReductions.R_mo_83550_R1

-- Step mo-83550.R1.H1 of MathOverflow 83550 (`n² |sin n| → ∞`): the analytic bridge.
-- Credit: @MarkClaf
-- No sorry, no axiom, no native_decide.

namespace OMA.R_mo_83550_R1

namespace Bridge83550

open Real

/-- On `[0, π]`, `sin u ≥ (2/π) min(u, π - u)`. -/
lemma sin_ge_chord {u : ℝ} (h0 : 0 ≤ u) (hpi : u ≤ Real.pi) :
    2 / Real.pi * min u (Real.pi - u) ≤ Real.sin u := by
  rcases lt_or_ge u (Real.pi / 2) with h | h
  · rw [min_eq_left (by linarith)]
    have := Real.mul_le_sin (x := u) h0 (by linarith)
    linarith
  · have hm : min u (Real.pi - u) = Real.pi - u := min_eq_right (by linarith)
    rw [hm]
    have hle : Real.pi - u ≤ Real.pi / 2 := by linarith
    have := Real.mul_le_sin (x := Real.pi - u) (by linarith [Real.pi_pos]) hle
    rwa [Real.sin_pi_sub] at this

lemma neg_one_zpow_sign (k : ℤ) : ((-1 : ℝ) ^ (-k)) = (-1 : ℝ) ^ k := by
  rw [zpow_neg]
  rcases Int.even_or_odd k with h | h
  · rw [Even.neg_one_zpow h]; norm_num
  · rw [Odd.neg_one_zpow h]; norm_num

/-- Distance of `y` to the nearest multiple `kπ` of `π`. -/
lemma abs_sub_round_lt (n : ℕ) :
    |(n : ℝ) - ((round ((n : ℝ) / Real.pi) : ℤ) : ℝ) * Real.pi| ≤ Real.pi / 2 := by
  have h := abs_sub_round ((n : ℝ) / Real.pi)
  have hpos : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hmul : |((n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ))| * Real.pi
      ≤ (1 / 2) * Real.pi :=
    mul_le_mul_of_nonneg_right h hpos
  have heq : ((n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)) * Real.pi
      = (n : ℝ) - (round ((n : ℝ) / Real.pi) : ℝ) * Real.pi := by field_simp
  have h1 : |(n : ℝ) - (round ((n : ℝ) / Real.pi) : ℝ) * Real.pi|
      = |((n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ))| * Real.pi := by
    rw [← heq, abs_mul, abs_of_pos Real.pi_pos]
  rw [h1]
  linarith [hmul]

/-- Chord bound on the distance to the nearest pole:
`(2/π) |y| ≤ |sin y|` when `|y| ≤ π/2`, via periodicity `sin y = ± sin(|y|)`. -/
lemma chord_of_small {y : ℝ} (hy : |y| ≤ Real.pi / 2) :
    2 / Real.pi * |y| ≤ |Real.sin y| := by
  have hsin': Real.sin |y| = |Real.sin y| := by
    rcases abs_cases y with ⟨h, hy0⟩ | ⟨h, hylt⟩
    · rw [h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos]))]
    · rw [h, Real.sin_neg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_lt hylt) (by linarith [Real.pi_pos]))]
  rw [← hsin']
  have hpos : 0 ≤ |y| := abs_nonneg y
  have hpi : |y| ≤ Real.pi := by linarith [Real.pi_pos]
  have := sin_ge_chord hpos hpi
  rw [min_eq_left (by linarith)] at this
  exact this

theorem H1_bridge
    (h : ∀ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℤ,
      C ≤ (n : ℝ) ^ 2 * |(n : ℝ) - m * Real.pi|) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h (max b 1 * 2 * Real.pi)
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set k : ℤ := round ((n : ℝ) / Real.pi) with hk
  have hclose : |(n : ℝ) - (k : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    simpa [hk] using abs_sub_round_lt n
  have hCbound := hN n hnN k
  set d : ℝ := (n : ℝ) - (k : ℝ) * Real.pi with hd
  have hdclose : |d| ≤ Real.pi / 2 := by rw [hd]; exact hclose
  have hkey_d : 2 / Real.pi * |d| ≤ |Real.sin d| := chord_of_small hdclose
  have hsind : |Real.sin d| = |Real.sin n| := by
    have e : d + (k:ℝ)*Real.pi = n := by rw [hd]; ring
    rw [← e, Real.sin_add_int_mul_pi d k, abs_mul]; simp
  have hkey : 2 / Real.pi * |(n:ℝ) - (k:ℝ)*Real.pi| ≤ |Real.sin n| := by
    rw [← hd, ← hsind]; exact hkey_d
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hpos2 : 0 < 2 / Real.pi := by positivity
  have hA : (2 / Real.pi) * ((n : ℝ) ^ 2 * |(n : ℝ) - (k : ℝ) * Real.pi|)
      ≤ (n : ℝ) ^ 2 * |Real.sin n| := by
    have := mul_le_mul_of_nonneg_left hkey (le_of_lt hn2pos)
    calc (2 / Real.pi) * ((n : ℝ) ^ 2 * |(n : ℝ) - (k : ℝ) * Real.pi|)
        = (n : ℝ) ^ 2 * ((2 / Real.pi) * |(n : ℝ) - (k : ℝ) * Real.pi|) := by ring
      _ ≤ (n : ℝ) ^ 2 * |Real.sin n| := this
  have hlower : (2 / Real.pi) * (max b 1 * 2 * Real.pi)
      ≤ (2 / Real.pi) * ((n : ℝ) ^ 2 * |(n : ℝ) - (k : ℝ) * Real.pi|) :=
    mul_le_mul_of_nonneg_left hCbound (le_of_lt hpos2)
  have hsimp : (2 / Real.pi) * (max b 1 * 2 * Real.pi) = 4 * max b 1 := by
    field_simp; ring
  rw [hsimp] at hlower
  have hb1 : b ≤ max b 1 := le_max_left _ _
  have hM : (1 : ℝ) ≤ max b 1 := le_max_right _ _
  nlinarith [hA, hlower, hb1, hM]

end Bridge83550

end OMA.R_mo_83550_R1

theorem OMA.solution : OMA.R_mo_83550_R1.H1 :=
  OMA.R_mo_83550_R1.Bridge83550.H1_bridge
