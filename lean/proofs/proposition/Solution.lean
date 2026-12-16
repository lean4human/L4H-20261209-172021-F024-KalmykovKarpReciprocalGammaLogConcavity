import Target
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

private noncomputable def lg (t : ℝ) : ℝ := Real.log (Real.Gamma t)
private noncomputable def gammaGap (t h : ℝ) : ℝ := lg (t - h) + lg (t + h) - 2 * lg t
private noncomputable def gammaFactor (t h : ℝ) : ℝ := t ^ 2 / (t ^ 2 - h ^ 2)
private noncomputable def gammaMajorant (t h : ℝ) : ℝ := 1 + h ^ 2 / (t - 1)

private theorem lg_step {t : ℝ} (ht : 0 < t) : lg (t + 1) = lg t + Real.log t := by
  rw [lg, Real.Gamma_add_one ht.ne', Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]
  rfl

private theorem gamma_majorant_pos {t : ℝ} (ht : 1 < t) (h : ℝ) : 0 < gammaMajorant t h := by
  unfold gammaMajorant
  have hh := div_nonneg (sq_nonneg h) (sub_nonneg.mpr ht.le)
  linarith

private theorem gamma_factor_pos {t h : ℝ} (ht : 1 < t) (hlo : 0 ≤ h) (hhi : h ≤ 1) :
    0 < gammaFactor t h := by
  unfold gammaFactor
  have hh : (0 : ℝ) < t ^ 2 - h ^ 2 := by nlinarith [mul_pos (show 0 < t - h by linarith) (show 0 < t + h by linarith)]
  exact div_pos (by nlinarith) hh

private theorem gamma_gap_step {t h : ℝ} (ht : 1 < t) (hlo : 0 ≤ h) (hhi : h ≤ 1) :
    gammaGap t h = gammaGap (t + 1) h + Real.log (gammaFactor t h) := by
  unfold gammaGap
  rw [show t + 1 - h = (t - h) + 1 by ring, show t + 1 + h = (t + h) + 1 by ring,
    lg_step (show 0 < t - h by linarith), lg_step (show 0 < t + h by linarith),
    lg_step (show 0 < t by linarith)]
  unfold gammaFactor
  rw [show t ^ 2 - h ^ 2 = (t - h) * (t + h) by ring,
    Real.log_div (by positivity) (by apply mul_ne_zero <;> linarith),
    Real.log_mul (by linarith : t - h ≠ 0) (by linarith : t + h ≠ 0), pow_two,
    Real.log_mul (by linarith : t ≠ 0) (by linarith : t ≠ 0)]
  ring

private theorem gamma_gap_coarse {t h : ℝ} (ht : 1 < t) (hlo : 0 ≤ h) (hhi : h ≤ 1) :
    gammaGap t h ≤ h / (t - 1) := by
  have hc : ConvexOn ℝ (Set.Ioi 0) lg := Real.convexOn_log_Gamma
  have hp := hc.2 (show t ∈ Set.Ioi 0 from by change 0 < t; linarith)
    (show t + 1 ∈ Set.Ioi 0 from by change 0 < t + 1; linarith) (sub_nonneg.mpr hhi) hlo
    (show (1 - h) + h = 1 by ring)
  have hm := hc.2 (show t ∈ Set.Ioi 0 from by change 0 < t; linarith)
    (show t - 1 ∈ Set.Ioi 0 from by change 0 < t - 1; linarith) (sub_nonneg.mpr hhi) hlo
    (show (1 - h) + h = 1 by ring)
  simp only [smul_eq_mul] at hp hm
  rw [show (1 - h) * t + h * (t + 1) = t + h by ring,
    lg_step (show 0 < t by linarith)] at hp
  rw [show (1 - h) * t + h * (t - 1) = t - h by ring] at hm
  have hprev : lg t = lg (t - 1) + Real.log (t - 1) := by
    simpa only [sub_add_cancel] using lg_step (show 0 < t - 1 by linarith)
  have hd : gammaGap t h ≤ h * (Real.log t - Real.log (t - 1)) := by
    unfold gammaGap
    nlinarith [congrArg (fun q : ℝ => h * q) hprev]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < t / (t - 1) from div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith : t ≠ 0) (by linarith : t - 1 ≠ 0),
    show t / (t - 1) - 1 = 1 / (t - 1) by field_simp; ring] at hlog
  calc
    gammaGap t h ≤ h * (Real.log t - Real.log (t - 1)) := hd
    _ ≤ h * (1 / (t - 1)) := mul_le_mul_of_nonneg_left hlog hlo
    _ = h / (t - 1) := by ring

private theorem gamma_majorant_mul {t h : ℝ} (ht : 1 < t) (hlo : 0 ≤ h) (hhi : h ≤ 1) :
    gammaFactor t h * gammaMajorant (t + 1) h ≤ gammaMajorant t h := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < t ^ 2 - h ^ 2 := by nlinarith [mul_pos (show 0 < t - h by linarith) (show 0 < t + h by linarith)]
  have hd : 0 < t - 1 := by linarith
  have hh : 0 ≤ h ^ 2 * (1 - h ^ 2) := by
    have h2 : 0 ≤ 1 - h ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ 1 - h by linarith) (show 0 ≤ 1 + h by linarith)]
    exact mul_nonneg (sq_nonneg h) h2
  unfold gammaFactor gammaMajorant
  rw [add_sub_cancel_right]
  rw [show t ^ 2 / (t ^ 2 - h ^ 2) * (1 + h ^ 2 / t) =
    (t ^ 2 + t * h ^ 2) / (t ^ 2 - h ^ 2) by field_simp]
  rw [show 1 + h ^ 2 / (t - 1) = (t - 1 + h ^ 2) / (t - 1) by field_simp]
  apply (div_le_div_iff₀ hs hd).mpr
  nlinarith

private theorem gamma_gap_majorant {t h : ℝ} (ht : 1 < t) (hlo : 0 ≤ h) (hhi : h ≤ 1) :
    gammaGap t h ≤ Real.log (gammaMajorant t h) := by
  have hstep (x : ℝ) (hx : 1 < x) : gammaGap x h - Real.log (gammaMajorant x h) ≤
      gammaGap (x + 1) h - Real.log (gammaMajorant (x + 1) h) := by
    have hp := gamma_factor_pos hx hlo hhi
    have hq := gamma_majorant_pos (t := x + 1) (by linarith) h
    have hl := Real.log_le_log (mul_pos hp hq) (gamma_majorant_mul hx hlo hhi)
    rw [Real.log_mul hp.ne' hq.ne'] at hl
    rw [gamma_gap_step hx hlo hhi]
    linarith
  let err (x : ℝ) := gammaGap x h - Real.log (gammaMajorant x h)
  have hmono (n : ℕ) : err t ≤ err (t + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.trans (hstep (t + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hupper (n : ℕ) : err (t + n) ≤ h / (t + n - 1) := by
    have hh : 1 < t + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hl : 0 ≤ Real.log (gammaMajorant (t + n) h) := by
      apply Real.log_nonneg
      unfold gammaMajorant
      linarith [div_nonneg (sq_nonneg h) (show 0 ≤ t + n - 1 by linarith)]
    exact (sub_le_self _ hl).trans (gamma_gap_coarse hh hlo hhi)
  by_contra! hbad
  have hpos : 0 < err t := sub_pos.mpr hbad
  obtain ⟨n, hn⟩ := exists_nat_gt (h / err t)
  have hn' : h / err t < t + (n : ℝ) - 1 := by linarith
  have hh : 0 < t + (n : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have bound : h / (t + (n : ℝ) - 1) < err t := by
    exact (div_lt_iff₀ hh).mpr (by simpa [mul_comm] using (div_lt_iff₀ hpos).mp hn')
  exact (not_lt_of_ge ((hmono n).trans (hupper n))) bound

private noncomputable def gammaRatioBound (t h : ℝ) : ℕ → ℝ
  | 0 => gammaMajorant t h
  | n + 1 => gammaFactor t h * gammaRatioBound (t + 1) h n

private theorem gammaRatioBound_pos {t h : ℝ} (ht : 1 < t) (hlo : 0 ≤ h) (hhi : h ≤ 1) (n : ℕ) :
    0 < gammaRatioBound t h n := by
  induction n generalizing t with
  | zero => exact gamma_majorant_pos ht h
  | succ n ih => exact mul_pos (gamma_factor_pos ht hlo hhi) (ih (by linarith))

private theorem gamma_gap_refined {t h : ℝ} (ht : 1 < t) (hlo : 0 ≤ h) (hhi : h ≤ 1) (n : ℕ) :
    gammaGap t h ≤ Real.log (gammaRatioBound t h n) := by
  induction n generalizing t with
  | zero => exact gamma_gap_majorant ht hlo hhi
  | succ n ih =>
    change gammaGap t h ≤ Real.log (gammaFactor t h * gammaRatioBound (t + 1) h n)
    rw [gamma_gap_step ht hlo hhi, Real.log_mul (gamma_factor_pos ht hlo hhi).ne'
      (gammaRatioBound_pos (by linarith) hlo hhi n).ne']
    linarith [ih (t := t + 1) (by linarith)]

private noncomputable def flatCoeff (n : ℕ) : ℝ := if n < 11 then 1 else 0

private noncomputable def shiftProduct (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (u + (n : ℝ) + 1) * shiftProduct u n

private noncomputable def gammaNumeratorTerm (u : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => (19 / 10 : ℝ) ^ (n + 1) / shiftProduct u n

private noncomputable def gammaNumerator (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 11, gammaNumeratorTerm u n

private theorem gamma_shift_product {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.Gamma (u + (n : ℝ) + 1) = shiftProduct u n * Real.Gamma (u + 1) := by
  induction n with
  | zero => simp [shiftProduct]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih]
    simp only [shiftProduct]
    ring

private theorem flat_series_formula {u : ℝ} (hu : 0 < u) :
    (∑' n : ℕ, kalmykovKarpReciprocalGammaTerm flatCoeff (19 / 10) u n) =
    gammaNumerator u / Real.Gamma (u + 1) := by
  rw [tsum_eq_sum (s := Finset.range 11)]
  · unfold gammaNumerator
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_range.mp hn
    unfold kalmykovKarpReciprocalGammaTerm flatCoeff
    rw [ite_eq_left hn', one_mul]
    cases n with
    | zero =>
      simp [gammaNumeratorTerm, Real.Gamma_add_one hu.ne']
      field_simp [hu.ne', (Real.Gamma_pos_of_pos hu).ne']
    | succ n =>
      rw [Nat.cast_succ, ← add_assoc, gamma_shift_product hu]
      simp [gammaNumeratorTerm, div_div]
  · intro n hn
    have hh : ¬ n < 11 := by simpa only [Finset.mem_range] using hn
    simp [kalmykovKarpReciprocalGammaTerm, flatCoeff, hh]

private theorem flat_valid :
    (∀ n : ℕ, 0 ≤ flatCoeff n) ∧ (∃ n : ℕ, 0 < flatCoeff n) ∧
    (∀ N i : ℕ, flatCoeff N = 0 → flatCoeff (N + i) = 0) ∧
    (∀ n : ℕ, flatCoeff n * flatCoeff (n + 2) ≤ flatCoeff (n + 1) ^ 2) := by
  refine ⟨?_, ⟨0, by norm_num [flatCoeff]⟩, ?_, ?_⟩
  · intro n
    unfold flatCoeff
    split <;> norm_num
  · intro N i h
    by_cases hn : N < 11
    · simp [flatCoeff, hn] at h
    · have hni : ¬ N + i < 11 := by omega
      simp [flatCoeff, hni]
  · intro n
    by_cases h : n + 2 < 11
    · have h₁ : n + 1 < 11 := by omega
      have h₀ : n < 11 := by omega
      simp [flatCoeff, h, h₁, h₀]
    · simp only [flatCoeff, ite_eq_right h, mul_zero]
      exact sq_nonneg _

private theorem gamma_numeric_comparison :
    gammaRatioBound (211 / 200) (9 / 200) 10 <
    gammaNumerator (1 / 100) * gammaNumerator (1 / 10) / gammaNumerator (11 / 200) ^ 2 := by
  norm_num [gammaRatioBound, gammaFactor, gammaMajorant, gammaNumerator, Finset.sum_range_succ,
    gammaNumeratorTerm, shiftProduct]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  obtain ⟨hn, hp, hz, hc⟩ := flat_valid
  obtain ⟨hpositive, hconc⟩ := claim flatCoeff hn hp hz hc (19 / 10) (by norm_num)
  let lo : ℝ := 1 / 100
  let mid : ℝ := 11 / 200
  let hi : ℝ := 1 / 10
  have hlo : 0 < lo := by norm_num [lo]
  have hmid : 0 < mid := by norm_num [mid]
  have hhi : 0 < hi := by norm_num [hi]
  have gp (u : ℝ) (hu : 0 < u) : 0 < gammaNumerator u := by
    have hp := (hpositive u hu).2
    change 0 < ∑' n, kalmykovKarpReciprocalGammaTerm flatCoeff (19 / 10) u n at hp
    rw [flat_series_formula hu] at hp
    have hgam := Real.Gamma_pos_of_pos (by linarith : 0 < u + 1)
    have hmul := mul_pos hp hgam
    simpa only [div_mul_cancel₀ _ hgam.ne'] using hmul
  have hlog := hconc.2 (show lo ∈ Set.Ioi 0 from hlo) (show hi ∈ Set.Ioi 0 from hhi)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * lo + (1 / 2 : ℝ) * hi = mid by norm_num [lo, mid, hi]] at hlog
  rw [flat_series_formula hlo, flat_series_formula hmid, flat_series_formula hhi] at hlog
  rw [Real.log_div (gp lo hlo).ne' (Real.Gamma_pos_of_pos (by linarith : 0 < lo + 1)).ne',
      Real.log_div (gp mid hmid).ne' (Real.Gamma_pos_of_pos (by linarith : 0 < mid + 1)).ne',
      Real.log_div (gp hi hhi).ne' (Real.Gamma_pos_of_pos (by linarith : 0 < hi + 1)).ne'] at hlog
  have hgap := gamma_gap_refined (t := 211 / 200) (h := 9 / 200) (by norm_num) (by norm_num) (by norm_num) 10
  have hcmp := Real.log_lt_log (gammaRatioBound_pos (t := 211 / 200) (h := 9 / 200)
    (by norm_num) (by norm_num) (by norm_num) 10) gamma_numeric_comparison
  have hh := hgap.trans_lt hcmp
  unfold gammaGap lg at hh
  rw [show (211 / 200 : ℝ) - 9 / 200 = lo + 1 by norm_num [lo],
    show (211 / 200 : ℝ) + 9 / 200 = hi + 1 by norm_num [hi],
    show (211 / 200 : ℝ) = mid + 1 by norm_num [mid]] at hh
  change _ < Real.log (gammaNumerator lo * gammaNumerator hi / gammaNumerator mid ^ 2) at hh
  rw [Real.log_div (mul_ne_zero (gp lo hlo).ne' (gp hi hhi).ne') (pow_ne_zero 2 (gp mid hmid).ne'),
    Real.log_mul (gp lo hlo).ne' (gp hi hhi).ne', Real.log_pow] at hh
  norm_num at hh
  linarith only [hlog, hh]
