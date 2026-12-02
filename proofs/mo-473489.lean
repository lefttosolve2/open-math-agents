import OMAStatements.S_mo_473489
import Mathlib
namespace OMA.Sol
open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def K (t : ℝ) : ℕ := Nat.log 4 (Nat.log 2 ⌊t⌋₊)
noncomputable def F (t : ℝ) : ℝ := (1/2:ℝ)^(4^(K t+1))

lemma F_pos (t : ℝ) : 0 < F t := by unfold F; positivity

lemma F_anti : Antitone F := by
  intro s t hst
  have h1 : K s ≤ K t := Nat.log_mono_right (Nat.log_mono_right (Nat.floor_mono hst))
  unfold F
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (Nat.succ_le_succ h1)
  exact this

lemma log_lt' (b x y : ℕ) (hb : 1 < b) (hx : 0 < x) (h : y < b^x) : Nat.log b y < x := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simpa using hx
  · exact Nat.log_lt_of_lt_pow hy.ne' h

lemma F_at (k : ℕ) : F ((2:ℝ)^(4^k)) = (1/2:ℝ)^(4^(k+1)) := by
  have h1 : ((2:ℝ)^(4^k)) = ((2^(4^k) : ℕ) : ℝ) := by push_cast; rfl
  unfold F K
  rw [h1, Nat.floor_natCast, Nat.log_pow (by norm_num), Nat.log_pow (by norm_num)]

lemma F_on (n : ℕ) (x : ℝ) (hx0 : (2:ℝ)^(4^n) ≤ x) (hx : x < (2:ℝ)^(4^(n+1))) :
    (1/2:ℝ)^(4^(n+1)) ≤ F x := by
  have hx0' : 0 ≤ x := le_trans (by positivity) hx0
  have h1 : ⌊x⌋₊ < 2^(4^(n+1)) := by
    rw [Nat.floor_lt hx0']; exact_mod_cast hx
  have h2 : Nat.log 2 ⌊x⌋₊ < 4^(n+1) := log_lt' 2 _ _ (by norm_num) (by positivity) h1
  have h3 : K x < n + 1 := log_lt' 4 _ _ (by norm_num) (by omega) h2
  unfold F
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma J_lb (n : ℕ) :
    ENNReal.ofReal (1/2) ≤ ∫⁻ x in Set.Ico ((2:ℝ)^(4^n)) ((2:ℝ)^(4^(n+1))), ENNReal.ofReal (F x) := by
  have hmono : ∫⁻ x in Set.Ico ((2:ℝ)^(4^n)) ((2:ℝ)^(4^(n+1))), ENNReal.ofReal ((1/2:ℝ)^(4^(n+1)))
      ≤ ∫⁻ x in Set.Ico ((2:ℝ)^(4^n)) ((2:ℝ)^(4^(n+1))), ENNReal.ofReal (F x) := by
    apply setLIntegral_mono' measurableSet_Ico
    intro x hx
    exact ENNReal.ofReal_le_ofReal (F_on n x hx.1 hx.2)
  refine le_trans ?_ hmono
  rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e1 : (2:ℝ)^(4^(n+1)) = 2^(4^n) * 2^(4^n*3) := by
    rw [← pow_add]; congr 1; ring
  have e2 : (1/2:ℝ)^(4^(n+1)) * (2:ℝ)^(4^(n+1)) = 1 := by
    rw [← mul_pow]; norm_num
  have e3 : (2:ℝ)^(4^n) * 2 ≤ (2:ℝ)^(4^(n+1)) := by
    rw [← pow_succ]
    apply pow_le_pow_right₀ (by norm_num)
    have : 0 < 4^n := by positivity
    rw [pow_succ]; omega
  have hc : 0 < (1/2:ℝ)^(4^(n+1)) := by positivity
  nlinarith

lemma G (n : ℕ) : ENNReal.ofReal ((n:ℝ)/2) ≤
    ∫⁻ x in Set.Ico (0:ℝ) ((2:ℝ)^(4^n)), ENNReal.ofReal (F x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : Set.Ico (0:ℝ) ((2:ℝ)^(4^(n+1))) =
        Set.Ico 0 ((2:ℝ)^(4^n)) ∪ Set.Ico ((2:ℝ)^(4^n)) ((2:ℝ)^(4^(n+1))) := by
      rw [Set.Ico_union_Ico_eq_Ico (by positivity)]
      apply pow_le_pow_right₀ (by norm_num)
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hu, lintegral_union measurableSet_Ico (Set.Ico_disjoint_Ico_same)]
    have : ((n+1:ℕ):ℝ)/2 = (n:ℝ)/2 + 1/2 := by push_cast; ring
    rw [this, ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact add_le_add ih (J_lb n)

lemma F_int : (∫⁻ t in Set.Ici (0:ℝ), ENNReal.ofReal (F t)) = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
  have h1 := G (2*n)
  have h2 : ∫⁻ x in Set.Ico (0:ℝ) ((2:ℝ)^(4^(2*n))), ENNReal.ofReal (F x) ≤
      ∫⁻ t in Set.Ici (0:ℝ), ENNReal.ofReal (F t) :=
    lintegral_mono_set (Set.Ico_subset_Ici_self)
  have : ((2*n:ℕ):ℝ)/2 = (n:ℝ) := by push_cast; ring
  rw [this, ENNReal.ofReal_natCast] at h1
  exact absurd (lt_of_lt_of_le hn (h1.trans h2)) (lt_irrefl _)

end OMA.Sol

theorem OMA.solution : type_of% @OMA.S_mo_473489.main := by
  intro H
  obtain ⟨h, hpos, hanti, _, hle, _, hreg⟩ :=
    H OMA.Sol.F (fun t _ => OMA.Sol.F_pos t) (fun a _ b _ hab => OMA.Sol.F_anti hab) OMA.Sol.F_int
  clear H
  have h2 := hreg 2 two_pos
  have ev : ∀ᶠ t in Filter.atTop, (1/4:ℝ) < h (2*t) / h t :=
    h2.eventually (lt_mem_nhds (show (1/4:ℝ) < 2⁻¹ by norm_num))
  obtain ⟨T0, hT⟩ := Filter.eventually_atTop.1 ev
  set T := max T0 1 with hTdef
  have hT1 : 1 ≤ T := le_max_right _ _
  have hd : ∀ t ≥ T, h t ≤ 4 * h (2*t) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    have := hT t (le_trans (le_max_left _ _) ht)
    rw [lt_div_iff₀ (hpos t ht0)] at this
    linarith
  have hm : ∀ m : ℕ, h T ≤ 4^m * h (2^m * T) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hge : T ≤ 2^m * T := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
      have := hd _ hge
      have e : (2:ℝ)^(m+1) * T = 2 * (2^m * T) := by ring
      rw [e]
      calc h T ≤ 4^m * h (2^m * T) := ih
        _ ≤ 4^m * (4 * h (2 * (2^m * T))) := by gcongr
        _ = 4^(m+1) * h (2 * (2^m * T)) := by ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (hpos T (by linarith)) (by norm_num : (1/2:ℝ) < 1)
  have hm' := hm (4^k)
  have hle1 : h (2^(4^k) * T) ≤ (1/2:ℝ)^(4^(k+1)) := by
    refine le_trans (hle _ (by positivity)) ?_
    rw [← OMA.Sol.F_at k]
    apply OMA.Sol.F_anti
    exact le_mul_of_one_le_right (by positivity) hT1
  have h3 : h T ≤ (1/4:ℝ)^(4^k) := by
    refine le_trans hm' ?_
    refine le_trans (mul_le_mul_of_nonneg_left hle1 (by positivity)) ?_
    have : (1/2:ℝ)^(4^(k+1)) = (1/16:ℝ)^(4^k) := by
      rw [pow_succ, mul_comm, pow_mul]; norm_num
    rw [this, ← mul_pow]; norm_num
  have h4 : (1/4:ℝ)^(4^k) ≤ (1/2:ℝ)^k := by
    calc (1/4:ℝ)^(4^k) ≤ (1/2:ℝ)^(4^k) := by
          apply pow_le_pow_left₀ (by norm_num) (by norm_num)
      _ ≤ (1/2:ℝ)^k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_pow_self (by norm_num)).le
  linarith
