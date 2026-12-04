import OMAStatements.S_mo_163235
import Mathlib

namespace OMA.X_mo_163235
open OMA.S_mo_163235


noncomputable def Gp : ℕ → Polynomial ℚ
  | 0 => 1
  | m + 1 => ∑ k : Fin (m + 1), (((m + 1).choose k.val : ℕ) : Polynomial ℚ) *
      Polynomial.X ^ (k.val * (m + 1 - k.val)) * Gp k.val * Gp (m - k.val)
termination_by m => m
decreasing_by all_goals omega

lemma Gp_zero : Gp 0 = 1 := by rw [Gp]

lemma Gp_succ (m : ℕ) : Gp (m + 1) = ∑ k ∈ Finset.range (m + 1),
    (((m + 1).choose k : ℕ) : Polynomial ℚ) * Polynomial.X ^ (k * (m + 1 - k)) * Gp k * Gp (m - k) := by
  rw [Gp, Fin.sum_univ_eq_sum_range (fun k => (((m + 1).choose k : ℕ) : Polynomial ℚ) *
      Polynomial.X ^ (k * (m + 1 - k)) * Gp k * Gp (m - k))]

lemma c2 (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by ring, Nat.choose_succ_succ, Nat.choose_one_right, ih,
      Nat.choose_succ_succ b 1, Nat.choose_one_right]
    ring

lemma choose_split (m k : ℕ) (hk : k ≤ m) :
    (m + 1).choose 2 = k * (m + 1 - k) + (k.choose 2 + ((m - k).choose 2 + (m - k))) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  have e1 : k + j + 1 - k = j + 1 := by omega
  have e2 : k + j - k = j := by omega
  rw [e1, e2, show k + j + 1 = k + (j + 1) by ring, c2, Nat.choose_succ_succ j 1, Nat.choose_one_right]
  ring

lemma deg4 (c a : ℕ) (P Q : Polynomial ℚ) :
    ((c : Polynomial ℚ) * Polynomial.X ^ a * P * Q).natDegree ≤ a + P.natDegree + Q.natDegree := by
  have h1 : ((c : Polynomial ℚ)).natDegree ≤ 0 := by rw [Polynomial.natDegree_natCast]
  have h2 : (Polynomial.X ^ a : Polynomial ℚ).natDegree ≤ a := Polynomial.natDegree_X_pow_le _
  have := Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le
    (Polynomial.natDegree_mul_le_of_le h1 h2) (le_refl P.natDegree)) (le_refl Q.natDegree)
  simpa using this

lemma natDegree_Gp : ∀ m, (Gp m).natDegree ≤ m.choose 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [Gp_zero]; simp
    · rw [Gp_succ]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro k hk
      rw [Finset.mem_range] at hk
      have hk' : k ≤ m := by omega
      refine (deg4 _ _ _ _).trans ?_
      have := ih k (by omega)
      have := ih (m - k) (by omega)
      rw [choose_split m k hk']
      omega


lemma zero_of_deriv (c w : PowerSeries (Polynomial ℚ))
    (hd : PowerSeries.derivative (Polynomial ℚ) w = c * w)
    (h0 : PowerSeries.constantCoeff w = 0) : w = 0 := by
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
    · have h1 := congrArg (PowerSeries.coeff n) hd
      rw [PowerSeries.coeff_derivative] at h1
      have h2 : PowerSeries.coeff n (c * w) = 0 := by
        rw [PowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        intro p hp
        have hp2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have := ih p.2 (by omega)
        rw [map_zero] at this
        rw [this, mul_zero]
      rw [h2] at h1
      have hne : ((n : Polynomial ℚ) + 1) ≠ 0 := by
        have : ((n : Polynomial ℚ) + 1) = Polynomial.C ((n : ℚ) + 1) := by simp
        rw [this, Ne, Polynomial.C_eq_zero]; positivity
      rw [map_zero]
      exact (mul_eq_zero.mp h1).resolve_right hne

noncomputable def J (g : PowerSeries (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun i => if i = 0 then 0 else
    Polynomial.C ((i : ℚ)⁻¹) * Polynomial.X ^ (i - 1) * PowerSeries.coeff (i - 1) g

lemma dJ (g : PowerSeries (Polynomial ℚ)) :
    PowerSeries.derivative (Polynomial ℚ) (J g) = PowerSeries.rescale Polynomial.X g := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, J, PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
    if_neg (by omega), Nat.add_sub_cancel]
  have e : ((n : Polynomial ℚ) + 1) = Polynomial.C ((n : ℚ) + 1) := by simp
  have e2 : Polynomial.C (((n + 1 : ℕ) : ℚ)⁻¹) * Polynomial.C ((n : ℚ) + 1) = 1 := by
    rw [← Polynomial.C_mul, Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (by positivity),
      Polynomial.C_1]
  rw [e]
  linear_combination (Polynomial.X ^ n * PowerSeries.coeff n g) * e2

lemma key (g : PowerSeries (Polynomial ℚ)) (hg0 : PowerSeries.constantCoeff g = 1)
    (hg : PowerSeries.derivative (Polynomial ℚ) g = g ^ 2 * PowerSeries.rescale Polynomial.X g) :
    g * (1 - J g) = 1 := by
  have hw : PowerSeries.derivative (Polynomial ℚ) (g * (1 - J g) - 1) =
      (g * PowerSeries.rescale Polynomial.X g) * (g * (1 - J g) - 1) := by
    have hprod : ∀ a b : PowerSeries (Polynomial ℚ), PowerSeries.derivative (Polynomial ℚ) (a * b) =
        a * PowerSeries.derivative (Polynomial ℚ) b + b * PowerSeries.derivative (Polynomial ℚ) a :=
      fun a b => PowerSeries.derivativeFun_mul a b
    rw [map_sub, hprod, map_sub, PowerSeries.derivative_one, dJ, hg]
    ring
  have h0 : PowerSeries.constantCoeff (g * (1 - J g) - 1) = 0 := by
    have hJ : PowerSeries.constantCoeff (J g) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, J, PowerSeries.coeff_mk, if_pos rfl]
    rw [map_sub, map_mul, map_sub, hg0, hJ, map_one]
    ring
  exact sub_eq_zero.mp (zero_of_deriv _ _ hw h0)

noncomputable def A (g : PowerSeries (Polynomial ℚ)) (m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((m.factorial : ℕ) : ℚ) * PowerSeries.coeff m g

lemma fact_id (m k : ℕ) (hk : k ≤ m) :
    (((m + 1).factorial : ℕ) : ℚ) * (((m + 1 - k : ℕ) : ℚ))⁻¹ =
      (((m + 1).choose k : ℕ) : ℚ) * ((k.factorial : ℕ) : ℚ) * (((m - k).factorial : ℕ) : ℚ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 1 by omega)
  have h2 : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
    rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]
  rw [h2] at h1
  have hpos : ((m + 1 - k : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]; omega
  rw [← h1]
  push_cast
  field_simp

lemma Arec (g : PowerSeries (Polynomial ℚ)) (hg0 : PowerSeries.constantCoeff g = 1)
    (hg : PowerSeries.derivative (Polynomial ℚ) g = g ^ 2 * PowerSeries.rescale Polynomial.X g)
    (m : ℕ) : A g (m + 1) = ∑ k ∈ Finset.range (m + 1),
      (((m + 1).choose k : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m - k) * A g k * A g (m - k) := by
  have h := congrArg (PowerSeries.coeff (m + 1)) (key g hg0 hg)
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, if_neg (by omega), sub_eq_zero,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Nat.sub_self] at h
  have hJ0 : PowerSeries.coeff 0 (J g) = 0 := by rw [J, PowerSeries.coeff_mk, if_pos rfl]
  rw [hJ0, mul_zero, add_zero] at h
  rw [A, h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [J, PowerSeries.coeff_mk, if_neg (by omega), show m + 1 - k - 1 = m - k by omega, A, A]
  have hf := fact_id m k (by omega)
  have hC : Polynomial.C ((((m + 1).factorial : ℕ) : ℚ)) * Polynomial.C ((((m + 1 - k : ℕ) : ℚ))⁻¹) =
      (((m + 1).choose k : ℕ) : Polynomial ℚ) * Polynomial.C (((k.factorial : ℕ) : ℚ)) *
        Polynomial.C ((((m - k).factorial : ℕ) : ℚ)) := by
    rw [← Polynomial.C_mul, hf, Polynomial.C_mul, Polynomial.C_mul, map_natCast]
  linear_combination (PowerSeries.coeff k g * Polynomial.X ^ (m - k) * PowerSeries.coeff (m - k) g) * hC

lemma reflect_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add, ih]

lemma reflect_pad (P : Polynomial ℚ) (N e : ℕ) (hP : P.natDegree ≤ N) :
    Polynomial.reflect (N + e) P = Polynomial.reflect N P * Polynomial.X ^ e := by
  have := Polynomial.reflect_mul P 1 hP (show (1 : Polynomial ℚ).natDegree ≤ e by simp)
  rw [mul_one] at this
  rw [this, show (1 : Polynomial ℚ) = Polynomial.C 1 by simp, Polynomial.reflect_C]
  simp

lemma Rterm (m k : ℕ) (hk : k ≤ m) :
    Polynomial.reflect ((m + 1).choose 2) ((((m + 1).choose k : ℕ) : Polynomial ℚ) *
        Polynomial.X ^ (k * (m + 1 - k)) * Gp k * Gp (m - k)) =
      (((m + 1).choose k : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m - k) *
        Polynomial.reflect (k.choose 2) (Gp k) * Polynomial.reflect ((m - k).choose 2) (Gp (m - k)) := by
  rw [choose_split m k hk, ← map_natCast Polynomial.C, mul_assoc, mul_assoc, Polynomial.reflect_C_mul]
  have d1 : (Gp k * Gp (m - k)).natDegree ≤ k.choose 2 + ((m - k).choose 2 + (m - k)) := by
    refine Polynomial.natDegree_mul_le_of_le (natDegree_Gp k) ?_
    have := natDegree_Gp (m - k); omega
  rw [Polynomial.reflect_mul _ _ (Polynomial.natDegree_X_pow_le _) d1, Polynomial.reflect_monomial,
    Polynomial.revAt_le (le_refl _), Nat.sub_self, pow_zero, one_mul,
    Polynomial.reflect_mul _ _ (natDegree_Gp k) (by have := natDegree_Gp (m - k); omega),
    reflect_pad _ _ _ (natDegree_Gp (m - k))]
  ring

lemma A_eq (g : PowerSeries (Polynomial ℚ)) (hg0 : PowerSeries.constantCoeff g = 1)
    (hg : PowerSeries.derivative (Polynomial ℚ) g = g ^ 2 * PowerSeries.rescale Polynomial.X g) :
    ∀ m, A g m = Polynomial.reflect (m.choose 2) (Gp m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [A, Gp_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0,
        show (1 : Polynomial ℚ) = Polynomial.C 1 by simp, Polynomial.reflect_C]
      simp
    · rw [Arec g hg0 hg, Gp_succ, reflect_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Rterm m k (by omega), ih k (by omega), ih (m - k) (by omega)]

lemma coeff_final (g : PowerSeries (Polynomial ℚ)) (hg0 : PowerSeries.constantCoeff g = 1)
    (hg : PowerSeries.derivative (Polynomial ℚ) g = g ^ 2 * PowerSeries.rescale Polynomial.X g)
    (n : ℕ) :
    (PowerSeries.coeff (n + 1) g).coeff (n.choose 2) * (((n + 1).factorial : ℕ) : ℚ) =
      (Gp (n + 1)).coeff n := by
  have h := congrArg (fun P => Polynomial.coeff P (n.choose 2)) (A_eq g hg0 hg (n + 1))
  simp only [A, Polynomial.coeff_C_mul, Polynomial.coeff_reflect] at h
  have e : (n + 1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  rw [e, Polynomial.revAt_le (by omega), show n + n.choose 2 - n.choose 2 = n by omega] at h
  rw [← h]
  ring




def hgt : List ℕ → ℕ
  | [] => 0
  | a :: L => max (a + 1) (hgt L + 1)

lemma hgt_le_iff (L : List ℕ) (m : ℕ) :
    hgt L ≤ m ↔ ∀ i (h : i < L.length), L[i] + i + 1 ≤ m := by
  induction L generalizing m with
  | nil => simp [hgt]
  | cons a L ih =>
    simp only [hgt, max_le_iff, List.length_cons]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases i with _ | i
      · simpa using h1
      · have := (ih (m - 1)).mp (by omega) i (by omega)
        simp only [List.getElem_cons_succ]
        omega
    · intro h
      have h0 := h 0 (by omega)
      simp only [List.getElem_cons_zero] at h0
      refine ⟨by omega, ?_⟩
      have : hgt L ≤ m - 1 := (ih (m - 1)).mpr (fun i hi => by
        have := h (i + 1) (by omega)
        simp only [List.getElem_cons_succ] at this
        omega)
      omega

def Good (m : ℕ) (L : List ℕ) : Prop := L.Pairwise (· ≥ ·) ∧ (∀ x ∈ L, 0 < x) ∧ hgt L ≤ m

instance (m : ℕ) : DecidablePred (Good m) := fun L => by unfold Good; infer_instance

def Lists (m : ℕ) : Finset (List ℕ) :=
  ((Finset.range (m + 1)).biUnion fun len =>
    (Finset.univ : Finset (Fin len → Fin (m + 1))).image fun f => List.ofFn fun i => (f i : ℕ)).filter
      (Good m)

lemma mem_Lists (m : ℕ) (L : List ℕ) : L ∈ Lists m ↔ Good m L := by
  unfold Lists
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hG
    refine ⟨?_, hG⟩
    have hb := (hgt_le_iff L m).mp hG.2.2
    rw [Finset.mem_biUnion]
    have hlen : L.length ≤ m := by
      rcases Nat.eq_zero_or_pos L.length with h | h
      · omega
      · have := hb (L.length - 1) (by omega); omega
    refine ⟨L.length, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i => ⟨L[i.val], by have := hb i.val i.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp


lemma am_split (f : ℕ × ℕ → ℕ) (hf : ∀ a b, f (a, b) = a + b) (P μ : List ℕ) (k s : ℕ)
    (hP : ∀ r (h : r < P.length), P[r] + r < k + P.length)
    (hμ : ∀ t (h : t < μ.length), μ[t] + (P.length + 1 + t) ≤ k + P.length) :
    ((P ++ k :: μ).zipIdx s).argmax f = some (k, s + P.length) := by
  induction P generalizing s with
  | nil =>
    simp only [List.nil_append, List.zipIdx_cons, List.length_nil, add_zero]
    rw [List.argmax_cons]
    rcases hc : (μ.zipIdx (s + 1)).argmax f with _ | c
    · rfl
    · simp only
      have hm := List.argmax_mem hc
      obtain ⟨c1, c2⟩ := c
      obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hm
      have := hμ (c2 - (s + 1)) (by omega)
      rw [if_neg]
      rw [hf, hf, h3]
      simp only [List.length_nil] at this
      omega
  | cons p P ih =>
    simp only [List.cons_append, List.zipIdx_cons, List.length_cons]
    rw [List.argmax_cons, ih (s + 1)]
    · simp only
      have := hP 0 (by simp)
      simp only [List.getElem_cons_zero, List.length_cons] at this
      rw [if_pos (by rw [hf, hf]; omega)]
      congr 2
      omega
    · intro r hr
      have := hP (r + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.length_cons] at this
      omega
    · intro t ht
      have := hμ t ht
      simp only [List.length_cons] at this
      omega

lemma map_sub_le (L : List ℕ) (w : ℕ) : (L.map (· - w)).sum ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; omega

lemma sum_map_sub_le (L : List ℕ) (w : ℕ) (hw : w ∈ L) : (L.map (· - w)).sum + w ≤ L.sum := by
  induction L with
  | nil => simp at hw
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with h | h
    · subst h
      have : (L.map (· - w)).sum ≤ L.sum := map_sub_le L w
      simp only [Nat.sub_self]
      omega
    · have := ih h
      omega

lemma sum_filter_ne (L : List ℕ) : (L.filter (· ≠ 0)).sum = L.sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases ha : a = 0 <;> simp_all [List.filter_cons]

lemma PS_fuel : ∀ (n : ℕ) (L : List ℕ), L.sum ≤ n → (∀ x ∈ L, 0 < x) →
    ∀ f, L.sum ≤ f → partitionStatistic f L = partitionStatistic L.sum L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hLn hpos f hf
    rcases L with _ | ⟨a, L⟩
    · rcases f with _ | f
      · rfl
      · simp [partitionStatistic]
    · have ha := hpos a (by simp)
      have hs : 0 < (a :: L).sum := by simp; omega
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      obtain ⟨s, hs'⟩ : ∃ s, (a :: L).sum = s + 1 := ⟨(a :: L).sum - 1, by omega⟩
      rw [hs']
      simp only [partitionStatistic]
      rcases hc : ((a :: L).zipIdx).argmax (fun (width, index) => width + index) with _ | ⟨w, idx⟩
      · simp only [hc]
      · simp only [hc]
        have hm := List.argmax_mem hc
        obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hm
        simp only [Nat.sub_zero] at h3
        simp only [List.length_cons, zero_add] at h2
        have hwmem : w ∈ a :: L := by rw [h3]; exact List.getElem_mem _
        have hwpos : 0 < w := hpos w hwmem
        -- drop part
        have hd : ((a :: L).drop (idx + 1)).sum + w ≤ (a :: L).sum := by
          have e := List.sum_take_add_sum_drop (a :: L) (idx + 1)
          have : w ≤ ((a :: L).take (idx + 1)).sum := by
            apply List.le_sum_of_mem
            have hlt : idx < ((a :: L).take (idx + 1)).length := by simp; omega
            have hw' : ((a :: L).take (idx + 1))[idx] = w := by rw [List.getElem_take, h3]
            exact hw' ▸ List.getElem_mem hlt
          omega
        have hdpos : ∀ x ∈ (a :: L).drop (idx + 1), 0 < x := fun x hx => hpos x (List.mem_of_mem_drop hx)
        -- filter part
        have hν : (((a :: L).map (· - w)).filter (· ≠ 0)).sum + w ≤ (a :: L).sum := by
          rw [sum_filter_ne]; exact sum_map_sub_le _ _ hwmem
        have hνpos : ∀ x ∈ ((a :: L).map (· - w)).filter (· ≠ 0), 0 < x := by
          intro x hx
          rw [List.mem_filter] at hx
          have := hx.2
          simp only [ne_eq, decide_eq_true_eq] at this
          omega
        rw [ih _ (by omega) ((a :: L).drop (idx + 1)) le_rfl hdpos f (by omega),
          ih _ (by omega) ((a :: L).drop (idx + 1)) le_rfl hdpos s (by omega),
          ih _ (by omega) (((a :: L).map (· - w)).filter (· ≠ 0)) le_rfl hνpos f (by omega),
          ih _ (by omega) (((a :: L).map (· - w)).filter (· ≠ 0)) le_rfl hνpos s (by omega)]


lemma hgt_len (L : List ℕ) : L.length ≤ hgt L := by
  induction L with
  | nil => simp [hgt]
  | cons a L ih => simp only [hgt, List.length_cons]; omega

lemma hgt_append (A B : List ℕ) : hgt (A ++ B) = max (hgt A) (hgt B + A.length) := by
  induction A with
  | nil => simp [hgt]
  | cons a A ih =>
    simp only [List.cons_append, hgt, ih, List.length_cons]
    have := hgt_len A
    omega

lemma hgt_rep0 (j : ℕ) : hgt (List.replicate j 0) = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ, hgt, ih]; omega

lemma hgt_map_add (X : List ℕ) (k : ℕ) : hgt (X.map (· + k)) ≤ hgt X + k := by
  induction X with
  | nil => simp [hgt]
  | cons a X ih => simp only [List.map_cons, hgt]; omega

lemma mem_lt_hgt (L : List ℕ) (x : ℕ) (hx : x ∈ L) : x + 1 ≤ hgt L := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    simp only [hgt]
    rcases List.mem_cons.mp hx with h | h
    · subst h; omega
    · have := ih h; omega

lemma hgt_le_sum (L : List ℕ) (h : ∀ x ∈ L, 0 < x) : hgt L ≤ L.sum + 1 := by
  induction L with
  | nil => simp [hgt]
  | cons a L ih =>
    simp only [hgt, List.sum_cons]
    have := ih (fun x hx => h x (by simp [hx]))
    have := h a (by simp)
    omega

lemma sum_map_addk (X : List ℕ) (k : ℕ) : (X.map (· + k)).sum = X.sum + X.length * k := by
  induction X with
  | nil => simp
  | cons a X ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

lemma split_top (k : ℕ) : ∀ (Q : List ℕ), (∀ x ∈ Q, k ≤ x) → Q.Pairwise (· ≥ ·) →
    (∀ r (h : r < Q.length), Q[r] + r < k + Q.length) →
    ((Q.map (· - k)).filter (· ≠ 0)) ++
        List.replicate (Q.length - ((Q.map (· - k)).filter (· ≠ 0)).length) 0 = Q.map (· - k) ∧
      hgt ((Q.map (· - k)).filter (· ≠ 0)) ≤ Q.length := by
  intro Q
  induction Q with
  | nil => intros; simp [hgt]
  | cons q Q ih =>
    intro hk hp hr
    rw [List.pairwise_cons] at hp
    have h0 := hr 0 (by simp)
    simp only [List.getElem_cons_zero, List.length_cons] at h0
    by_cases hq : q = k
    · subst hq
      have hrep : Q.map (· - q) = List.replicate Q.length 0 := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp, fun x hx => ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have := hp.1 y hy
        omega
      simp [hrep, hgt, List.replicate_succ]
    · have hqk : k < q := lt_of_le_of_ne (hk q (by simp)) (Ne.symm hq)
      obtain ⟨ih1, ih2⟩ := ih (fun x hx => hk x (by simp [hx])) hp.2 (by
        intro r hr'
        have := hr (r + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, List.length_cons] at this
        omega)
      have hf : ((q :: Q).map (· - k)).filter (· ≠ 0) = (q - k) :: (Q.map (· - k)).filter (· ≠ 0) := by
        simp only [List.map_cons]
        rw [List.filter_cons_of_pos (by simp; omega)]
      rw [hf]
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, List.cons_append, List.map_cons]
        have hl : Q.length + 1 - (((Q.map (· - k)).filter (· ≠ 0)).length + 1) =
            Q.length - ((Q.map (· - k)).filter (· ≠ 0)).length := by omega
        rw [hl, ih1]
      · simp only [hgt, List.length_cons]
        omega

lemma PS_step (s : ℕ) (L : List ℕ) (k i : ℕ)
    (h : ∀ f : ℕ × ℕ → ℕ, (∀ a b, f (a, b) = a + b) → L.zipIdx.argmax f = some (k, i)) :
    partitionStatistic (s + 1) L = (i + 1 + k).choose (i + 1) * partitionStatistic s (L.drop (i + 1)) *
      partitionStatistic s ((L.map (· - k)).filter (· ≠ 0)) := by
  simp only [partitionStatistic]
  split
  next heq =>
    rw [h] at heq
    · cases heq
    · intro a b; rfl
  next w idx heq =>
    rw [h] at heq
    · cases heq; rfl
    · intro a b; rfl

def bld (m : ℕ) (x : Σ _ : ℕ, List ℕ × List ℕ) : List ℕ :=
  (x.2.2 ++ List.replicate (m - x.1 - x.2.2.length) 0).map (· + x.1) ++ x.1 :: x.2.1

def dec (L : List ℕ) : Σ _ : ℕ, List ℕ × List ℕ :=
  match L.zipIdx.argmax (fun p : ℕ × ℕ => p.1 + p.2) with
  | none => ⟨0, ([], [])⟩
  | some p => ⟨p.1, (L.drop (p.2 + 1), (L.map (· - p.1)).filter (· ≠ 0))⟩

def T (m : ℕ) : Finset (Σ _ : ℕ, List ℕ × List ℕ) :=
  (Finset.Ico 1 (m + 1)).sigma fun k => Lists k ×ˢ Lists (m - k)

lemma A_props (m : ℕ) (x : Σ _ : ℕ, List ℕ × List ℕ) (hx : x ∈ T m) :
    dec (bld m x) = x ∧ Good (m + 1) (bld m x) ∧ ¬ Good m (bld m x) ∧
    (bld m x).sum = x.2.1.sum + x.2.2.sum + x.1 * (m + 1 - x.1) ∧
    partitionStatistic (bld m x).sum (bld m x) =
      (m + 1).choose x.1 * partitionStatistic x.2.1.sum x.2.1 * partitionStatistic x.2.2.sum x.2.2 := by
  obtain ⟨k, μ, ν⟩ := x
  simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, mem_Lists] at hx
  obtain ⟨⟨hk1, hkm⟩, ⟨hμp, hμpos, hμh⟩, ⟨hνp, hνpos, hνh⟩⟩ := hx
  have hνl : ν.length ≤ m - k := (hgt_len ν).trans hνh
  set P := (ν ++ List.replicate (m - k - ν.length) 0).map (· + k) with hPdef
  have hPl : P.length = m - k := by simp [P]; omega
  have hb : bld m ⟨k, (μ, ν)⟩ = P ++ k :: μ := rfl
  rw [hb]
  simp only
  have hPh : hgt (ν ++ List.replicate (m - k - ν.length) 0) ≤ m - k := by
    rw [hgt_append, hgt_rep0]; omega
  have hPi : ∀ r (h : r < P.length), P[r] + r < k + P.length := by
    intro r hr
    have hr' : r < (ν ++ List.replicate (m - k - ν.length) 0).length := by simpa [P] using hr
    have := (hgt_le_iff _ _).mp hPh r hr'
    have hl : (ν ++ List.replicate (m - k - ν.length) 0).length = m - k := by simp; omega
    simp only [P, List.getElem_map, List.length_map, hl]
    omega
  have hμi : ∀ t (h : t < μ.length), μ[t] + (P.length + 1 + t) ≤ k + P.length := by
    intro t ht
    have := (hgt_le_iff _ _).mp hμh t ht
    omega
  have am : ∀ f : ℕ × ℕ → ℕ, (∀ a b, f (a, b) = a + b) →
      (P ++ k :: μ).zipIdx.argmax f = some (k, P.length) := by
    intro f hf
    have := am_split f hf P μ k 0 hPi hμi
    simpa using this
  have hμlt : ∀ x ∈ μ, x < k := fun x hx => by have := mem_lt_hgt μ x hx; omega
  have hdrop : (P ++ k :: μ).drop (P.length + 1) = μ := by
    have : P ++ k :: μ = (P ++ [k]) ++ μ := by simp
    rw [this]; exact List.drop_left' (by simp)
  have hfil : ((P ++ k :: μ).map (· - k)).filter (· ≠ 0) = ν := by
    have e1 : P.map (· - k) = ν ++ List.replicate (m - k - ν.length) 0 := by
      simp [P, List.map_map, Function.comp_def]
    have e2 : (μ.map (· - k)).filter (· ≠ 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      have := hμlt y hy
      simp; omega
    have e3 : ν.filter (· ≠ 0) = ν := by
      rw [List.filter_eq_self]
      intro a ha; have := hνpos a ha; simp; omega
    rw [List.map_append, List.filter_append, e1, List.map_cons, List.filter_cons, List.filter_append, e2, e3]
    simp
  have hPge : ∀ a ∈ P, k ≤ a := by
    intro a ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    omega
  have hPp : P.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    have : (ν ++ List.replicate (m - k - ν.length) 0).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨hνp, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro a _ b hb
      rw [List.eq_of_mem_replicate hb]
      exact Nat.zero_le a
    exact this.imp (fun h => by omega)
  have hsum : (P ++ k :: μ).sum = μ.sum + ν.sum + k * (m + 1 - k) := by
    have e : m + 1 - k = (m - k) + 1 := by omega
    rw [e]
    simp only [List.sum_append, List.sum_cons, P, sum_map_addk, List.length_append, List.length_replicate,
      List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
    have e2 : ν.length + (m - k - ν.length) = m - k := by omega
    rw [e2]; ring
  have hhgt : hgt (P ++ k :: μ) = m + 1 := by
    rw [hgt_append, hPl]
    have : hgt P ≤ hgt (ν ++ List.replicate (m - k - ν.length) 0) + k := hgt_map_add _ k
    have hk' : hgt (k :: μ) = max (k + 1) (hgt μ + 1) := rfl
    rw [hk']
    omega
  refine ⟨?_, ⟨?_, ?_, by omega⟩, fun h => by have := h.2.2; omega, hsum, ?_⟩
  · unfold dec
    rw [am _ (fun _ _ => rfl)]
    simp only
    rw [hdrop, hfil]
  · rw [List.pairwise_append]
    refine ⟨hPp, List.pairwise_cons.mpr ⟨fun x hx => (hμlt x hx).le, hμp⟩, ?_⟩
    intro a ha b hb
    have := hPge a ha
    rcases List.mem_cons.mp hb with h | h
    · omega
    · have := hμlt b h; omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · have := hPge x h; omega
    · rcases List.mem_cons.mp h with h | h
      · omega
      · exact hμpos x h
  · have hpos : 0 < k * (m + 1 - k) := Nat.mul_pos (by omega) (by omega)
    obtain ⟨s, hs⟩ : ∃ s, μ.sum + ν.sum + k * (m + 1 - k) = s + 1 := ⟨μ.sum + ν.sum + k * (m + 1 - k) - 1, by omega⟩
    rw [hsum, hs, PS_step s _ k P.length am, hdrop, hfil]
    have hμs : μ.sum ≤ s := by omega
    have hνs : ν.sum ≤ s := by omega
    rw [PS_fuel μ.sum μ le_rfl hμpos s hμs, PS_fuel ν.sum ν le_rfl hνpos s hνs, hPl]
    have : m - k + 1 + k = m + 1 := by omega
    rw [this, Nat.choose_symm_of_eq_add (by omega : m + 1 = (m - k + 1) + k)]


lemma B_props (m : ℕ) (L : List ℕ) (h1 : Good (m + 1) L) (h2 : ¬ Good m L) : ∃ x ∈ T m, bld m x = L := by
  classical
  obtain ⟨hp, hpos, hh⟩ := h1
  have hex : ∃ r, ∃ h : r < L.length, L[r] + r = m := by
    have : ¬ hgt L ≤ m := fun h => h2 ⟨hp, hpos, h⟩
    rw [hgt_le_iff] at this
    simp only [not_forall, not_le] at this
    obtain ⟨r, hr, hlt⟩ := this
    have := (hgt_le_iff L (m + 1)).mp hh r hr
    exact ⟨r, hr, by omega⟩
  obtain ⟨hi0, hki⟩ := Nat.find_spec hex
  set i0 := Nat.find hex with hi0def
  have hmin : ∀ r < i0, ∀ h : r < L.length, L[r] + r ≠ m := fun r hr h he => Nat.find_min hex hr ⟨h, he⟩
  set k := L[i0] with hkdef
  set Q := L.take i0 with hQ
  set D := L.drop (i0 + 1) with hD
  have hL : Q ++ k :: D = L := by
    rw [hQ, hD, hkdef, ← List.drop_eq_getElem_cons hi0, List.take_append_drop]
  have hQl : Q.length = i0 := by simp [Q]; omega
  have hkpos : 0 < k := hpos k (List.getElem_mem _)
  have hpp := hp
  rw [← hL, List.pairwise_append, List.pairwise_cons] at hpp
  obtain ⟨hQp, ⟨hkD, hDp⟩, hQkD⟩ := hpp
  have hQk : ∀ x ∈ Q, k ≤ x := fun x hx => hQkD x hx k (by simp)
  have hQi : ∀ r (h : r < Q.length), Q[r] + r < k + Q.length := by
    intro r hr
    have hr' : r < L.length := by omega
    have e : Q[r] = L[r] := by simp [Q]
    have := (hgt_le_iff L (m + 1)).mp hh r hr'
    have := hmin r (by omega) hr'
    rw [e, hQl]; omega
  obtain ⟨hs1, hs2⟩ := split_top k Q hQk hQp hQi
  set ν := (Q.map (· - k)).filter (· ≠ 0) with hν
  refine ⟨⟨k, (D, ν)⟩, ?_, ?_⟩
  · simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product, mem_Lists]
    refine ⟨⟨by omega, by omega⟩, ⟨hDp, fun x hx => hpos x (List.mem_of_mem_drop hx), ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [hgt_le_iff]
      intro t ht
      have ht' : i0 + 1 + t < L.length := by simp [D] at ht; omega
      have e : D[t] = L[i0 + 1 + t] := by simp [D]
      have := (hgt_le_iff L (m + 1)).mp hh (i0 + 1 + t) ht'
      rw [e]; omega
    · apply List.Pairwise.filter
      rw [List.pairwise_map]
      exact hQp.imp (fun h => by omega)
    · intro x hx
      rw [hν, List.mem_filter] at hx
      have := hx.2
      simp only [ne_eq, decide_eq_true_eq] at this
      omega
    · omega
  · show (ν ++ List.replicate (m - k - ν.length) 0).map (· + k) ++ k :: D = L
    have e : m - k = Q.length := by omega
    rw [e, hs1, List.map_map]
    conv_rhs => rw [← hL]
    congr 1
    conv_rhs => rw [← List.map_id Q]
    apply List.map_congr_left
    intro a ha
    have := hQk a ha
    simp only [Function.comp_apply, id]
    omega

noncomputable def wt (L : List ℕ) : Polynomial ℚ :=
  Polynomial.C ((partitionStatistic L.sum L : ℕ) : ℚ) * Polynomial.X ^ L.sum

noncomputable def Gc (m : ℕ) : Polynomial ℚ := ∑ L ∈ Lists m, wt L

lemma Lists_zero : Lists 0 = {[]} := by
  ext L
  rw [mem_Lists, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, h⟩
    have := hgt_len L
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rintro rfl
    exact ⟨List.Pairwise.nil, by simp, by simp [hgt]⟩

lemma Gc_zero : Gc 0 = 1 := by
  simp [Gc, Lists_zero, wt, partitionStatistic]

lemma Gc_succ (m : ℕ) : Gc (m + 1) = Gc m + ∑ k ∈ Finset.Ico 1 (m + 1),
    (((m + 1).choose k : ℕ) : Polynomial ℚ) * Polynomial.X ^ (k * (m + 1 - k)) * Gc k * Gc (m - k) := by
  classical
  unfold Gc
  rw [← Finset.sum_filter_add_sum_filter_not (Lists (m + 1)) (Good m)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext L
    simp only [Finset.mem_filter, mem_Lists]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨h.1, h.2.1, by have := h.2.2; omega⟩, h⟩
  · rw [Finset.sum_nbij' dec (bld m) (t := T m)
      (g := fun x => (((m + 1).choose x.1 : ℕ) : Polynomial ℚ) * Polynomial.X ^ (x.1 * (m + 1 - x.1)) *
        (wt x.2.1 * wt x.2.2))]
    · rw [T, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.sum_product, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    · intro L hL
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Lists] at hL
      obtain ⟨x, hx, rfl⟩ := B_props m L hL.1 hL.2
      rw [(A_props m x hx).1]; exact hx
    · intro x hx
      obtain ⟨_, h1, h2, _⟩ := A_props m x hx
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Lists]
      exact ⟨h1, h2⟩
    · intro L hL
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Lists] at hL
      obtain ⟨x, hx, rfl⟩ := B_props m L hL.1 hL.2
      rw [(A_props m x hx).1]
    · intro x hx
      exact (A_props m x hx).1
    · intro L hL
      simp only [Finset.mem_filter, mem_Lists] at hL
      obtain ⟨x, hx, rfl⟩ := B_props m L hL.1 hL.2
      obtain ⟨hd, _, _, hs, hps⟩ := A_props m x hx
      rw [hd]
      simp only [wt]
      rw [hps, hs]
      simp only [Nat.cast_mul, map_mul, pow_add, map_natCast]
      ring



lemma Gc_eq : ∀ m, Gc m = Gp m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [Gc_zero, Gp_zero]
    · rw [Gc_succ, Gp_succ, Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range, ih m (by omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_mul, pow_zero, Gp_zero, Nat.sub_zero,
        add_tsub_cancel_right]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [add_comm 1 j, ih (j + 1) (by omega), ih (m - (j + 1)) (by omega)]

lemma coeff_Gc (N n : ℕ) : (Gc N).coeff n =
    ∑ L ∈ (Lists N).filter (fun L => L.sum = n), ((partitionStatistic L.sum L : ℕ) : ℚ) := by
  classical
  simp only [Gc, Polynomial.finset_sum_coeff, wt, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro L _
  by_cases h : L.sum = n
  · simp [h]
  · simp [h, Ne.symm h]

lemma part_sum (n : ℕ) : ∑ p : Nat.Partition n, ((partitionStatistic n (p.parts.sort (· ≥ ·)) : ℕ) : ℚ) =
    ∑ L ∈ (Lists (n + 1)).filter (fun L => L.sum = n), ((partitionStatistic L.sum L : ℕ) : ℚ) := by
  classical
  have hs : ∀ p : Nat.Partition n, (p.parts.sort (· ≥ ·)).sum = n := by
    intro p
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  apply Finset.sum_bij (fun p _ => p.parts.sort (· ≥ ·))
  · intro p _
    rw [Finset.mem_filter, mem_Lists]
    have hpos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun x hx => p.parts_pos ((Multiset.mem_sort _).mp hx)
    refine ⟨⟨Multiset.pairwise_sort _ _, hpos, ?_⟩, hs p⟩
    have := hgt_le_sum _ hpos
    rw [hs p] at this
    exact this
  · intro p _ q _ h
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq p.parts (· ≥ ·), h, Multiset.sort_eq]
  · intro L hL
    rw [Finset.mem_filter, mem_Lists] at hL
    obtain ⟨⟨hp, hpos, _⟩, hsum⟩ := hL
    refine ⟨⟨(L : Multiset ℕ), fun {i} hi => hpos i hi, by rw [Multiset.sum_coe, hsum]⟩, Finset.mem_univ _, ?_⟩
    simp only [Multiset.coe_sort, List.mergeSort_eq_self _ hp]
  · intro p _
    rw [hs p]

end OMA.X_mo_163235

open OMA.X_mo_163235 in
theorem OMA.solution : type_of% @OMA.S_mo_163235.main := by
  intro g hg0 hg n _
  have h1 := coeff_final g hg0 hg n
  have e : (n - 1) * n / 2 = n.choose 2 := by rw [Nat.choose_two_right, mul_comm]
  rw [e, h1, ← Gc_eq, coeff_Gc, part_sum]
