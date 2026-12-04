import OMAStatements.S_mo_499047

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal

namespace OMA.S_mo_499047

abbrev W (n : ℕ) := Fin n → Bool × Bool

def step : Bool × Bool → ℤ × ℤ
  | (true, true) => (1, 0)
  | (false, false) => (-1, 0)
  | (true, false) => (0, 1)
  | (false, true) => (0, -1)

def ps {n : ℕ} (w : W n) (t : ℕ) : ℤ × ℤ :=
  ∑ i : Fin n, if (i : ℕ) < t then step (w i) else 0

def tot {n : ℕ} (w : W n) : ℤ × ℤ := ∑ i, step (w i)

lemma ps_full {n} (w : W n) {t : ℕ} (h : n ≤ t) : ps w t = tot w := by
  simp [ps, tot, fun i : Fin n => lt_of_lt_of_le i.isLt h]

@[simp] lemma ps_zero {n} (w : W n) : ps w 0 = 0 := by simp [ps]

lemma ps_app {a b : ℕ} (u : W a) (v : W b) (t : ℕ) :
    ps (Fin.append u v) t = ps u t + ps v (t - a) := by
  rw [ps, Fin.sum_univ_add]
  congr 1
  · simp [ps]
  · unfold ps
    apply sum_congr rfl
    intro i hi
    have h : a + (i : ℕ) < t ↔ (i : ℕ) < t - a := by omega
    simp [h]

lemma tot_app {a b : ℕ} (u : W a) (v : W b) :
    tot (Fin.append u v) = tot u + tot v := by simp [tot, Fin.sum_univ_add]

noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0
noncomputable def av {n : ℕ} (f : W n → ℝ) : ℝ := (∑ w, f w) / 4 ^ n
noncomputable def mass {n : ℕ} (p : W n → Prop) : ℝ := av fun w => ind (p w)

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by by_cases h : p <;> simp [ind, h]

lemma av_mono {n} {f g : W n → ℝ} (h : ∀ w, f w ≤ g w) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (by positivity)

@[simp] lemma av_const {n : ℕ} (r : ℝ) : av (fun _ : W n => r) = r := by
  classical
  simp [av, Fintype.card_prod, nsmul_eq_mul]

lemma av_mul {n} (c : ℝ) (f : W n → ℝ) : av (fun w => c * f w) = c * av f := by
  rw [av, ← mul_sum, mul_div_assoc, av]

lemma av_mul_right {n} (f : W n → ℝ) (c : ℝ) : av (fun w => f w * c) = av f * c := by
  simpa [mul_comm] using av_mul c f

lemma av_sum {α : Type*} {n : ℕ} (s : Finset α) (f : α → W n → ℝ) :
    av (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, av (f i) := by
  simp only [av, ← sum_div]
  rw [sum_comm]

lemma av_app {a b : ℕ} (f : W (a+b) → ℝ) :
    av f = av (fun u : W a => av fun v : W b => f (Fin.append u v)) := by
  classical
  unfold av
  rw [← (Fin.appendEquiv a b).sum_comp f, Fintype.sum_prod_type, pow_add, ← sum_div]
  change (∑ u : W a, ∑ v : W b, f (Fin.append u v)) / (4 ^ a * 4 ^ b) = _
  ring

lemma av_comm {a b : ℕ} (f : W a → W b → ℝ) :
    (av fun u => av (f u)) = av fun v => av fun u => f u v := by
  simp only [av, ← sum_div]
  rw [sum_comm]
  ring

lemma mass_nonneg {n} (p : W n → Prop) : 0 ≤ mass p :=
  div_nonneg (sum_nonneg fun w _ => ind_nonneg _) (by positivity)

lemma mass_congr {n} {p q : W n → Prop} (h : ∀ w, p w ↔ q w) : mass p = mass q := by
  congr 1
  funext w
  rw [propext (h w)]

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p <;> by_cases k : q <;> simp [ind, h, k]

lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · simp [ind, hp, h hp]
  · simpa [ind, hp] using ind_nonneg q

lemma mass_app {a b} (p : W (a+b) → Prop) :
    mass p = av (fun u : W a => mass fun v : W b => p (Fin.append u v)) := av_app _

lemma mass_app_and {a b} {P : W (a+b) → Prop} (p : W a → Prop) (q : W b → Prop)
    (h : ∀ u v, P (Fin.append u v) ↔ p u ∧ q v) : mass P = mass p * mass q := by
  rw [mass_app]
  simp only [mass, h, ind_and, av_mul, av_mul_right]

@[simp] lemma mass_true (n : ℕ) : mass (fun _ : W n => True) = 1 := by simp [mass, ind]

lemma mass_union {n : ℕ} {α : Type*} (s : Finset α) (p : α → W n → Prop) :
    mass (fun w => ∃ i ∈ s, p i w) ≤ ∑ i ∈ s, mass (p i) := by
  simp only [mass, ← av_sum]
  apply av_mono
  intro w
  classical
  by_cases h : ∃ i ∈ s, p i w
  · obtain ⟨i,hi,hp⟩ := h
    simpa [ind, hp, show (∃ j ∈ s, p j w) from ⟨i,hi,hp⟩] using
      (single_le_sum (f := fun j => ind (p j w)) (fun _ _ => ind_nonneg _) hi)
  · simpa [ind, h] using (sum_nonneg (s := s) (f := fun j => ind (p j w)) fun _ _ => ind_nonneg _)

lemma mass_disj_le {n : ℕ} {α : Type*} (s : Finset α) (p : α → W n → Prop)
    (hd : ∀ w i j, i ∈ s → j ∈ s → p i w → p j w → i = j) :
    ∑ i ∈ s, mass (p i) ≤ 1 := by
  classical
  rw [← @av_const n 1]
  simp only [mass, ← av_sum]
  apply av_mono
  intro w
  by_cases h : ∃ i ∈ s, p i w
  · obtain ⟨i,hi,hp⟩ := h
    rw [sum_eq_single i]
    · simp [ind, hp]
    · intro j hj hji
      have hn : ¬ p j w := fun hq => hji (hd w j i hj hi hq hp)
      simp [ind, hn]
    · exact fun hn => (hn hi).elim
  · push Not at h
    rw [sum_eq_zero (fun i hi => by simp only [ind, if_neg (h i hi)])]
    norm_num

lemma mass_card {n} (p : W n → Prop) [DecidablePred p] :
    mass p = (Fintype.card {w // p w} : ℝ) / 4 ^ n := by
  have h (w : W n) : ind (p w) = (if p w then 1 else 0) := by
    by_cases hp : p w <;> simp [ind,hp]
  simp only [mass, av, h]
  rw [← sum_filter]
  simp [Fintype.card_subtype]

noncomputable def C (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

lemma C_succ (n : ℕ) : (2 * (n : ℝ) + 2) * C (n+1) = (2 * (n : ℝ) + 1) * C n := by
  have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  unfold C
  rw [pow_succ]
  field_simp
  linarith

lemma C_bounds (n : ℕ) : 1 / (4 * (n+1 : ℝ)) ≤ C n ^ 2 ∧ C n ^ 2 ≤ 1 / (n+1 : ℝ) := by
  have aux : ∀ k : ℕ, (1 : ℝ) ≤ (4 * (k : ℝ) + 1) * C k ^ 2 ∧ ((k : ℝ) + 1) * C k ^ 2 ≤ 1 := by
    intro k
    induction k with
    | zero => norm_num [C]
    | succ k ih =>
      have h := C_succ k
      have hp : 0 < 2 * (k : ℝ) + 2 := by positivity
      have he : C (k+1) = (2*(k : ℝ)+1) / (2*(k : ℝ)+2) * C k := by
        field_simp
        linarith only [h]
      have he2 : C (k+1)^2 = ((2*(k : ℝ)+1)^2 * C k^2) / (2*(k : ℝ)+2)^2 := by
        rw [he, mul_pow, div_pow, div_mul_eq_mul_div]
      constructor
      · push_cast
        rw [he2, ← mul_div_assoc]
        apply (le_div_iff₀ (sq_pos_of_pos hp)).2
        nlinarith only [mul_nonneg (sq_nonneg (2*(k : ℝ)+2)) (sub_nonneg.mpr ih.1), sq_nonneg (C k)]
      · push_cast
        rw [he2, ← mul_div_assoc]
        apply (div_le_iff₀ (sq_pos_of_pos hp)).2
        nlinarith only [mul_nonneg (sq_nonneg (2*(k : ℝ)+2)) (sub_nonneg.mpr ih.2), sq_nonneg (C k), mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sq_nonneg (C k))]
  refine ⟨(div_le_iff₀ (by positivity)).2 ?_, (le_div_iff₀ (by positivity)).2 ?_⟩
  · nlinarith only [(aux n).1, sq_nonneg (C n)]
  · simpa [mul_comm] using (aux n).2

noncomputable def bs {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => b i = true

def sign (b : Bool) : ℤ := if b then 1 else -1

lemma sign_sum {n : ℕ} (b : Fin n → Bool) : (∑ i, sign (b i)) = 2 * (bs b).card - (n : ℤ) := by
  have hh : ∀ x : Bool, sign x = (if x = true then (2 : ℤ) else 0) - 1 := by decide
  simp only [hh, sum_sub_distrib]
  rw [← sum_filter]
  simp [bs, mul_comm]

noncomputable def boolEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := bs
  invFun s i := decide (i ∈ s)
  left_inv b := by funext i; cases h : b i <;> simp [bs, h]
  right_inv s := by ext i; simp [bs]

lemma card_bs (n k : ℕ) : Fintype.card {b : Fin n → Bool // (bs b).card = k} = n.choose k := by
  classical
  let e : {b : Fin n → Bool // (bs b).card = k} ≃ ↥((univ : Finset (Fin n)).powersetCard k) :=
    { toFun := fun b => ⟨bs b, by simp [b.property]⟩
      invFun := fun s => ⟨(boolEquiv n).symm s, by
        change ((boolEquiv n) ((boolEquiv n).symm s)).card = k
        simpa using (mem_powersetCard.mp s.property).2⟩
      left_inv := fun b => Subtype.ext ((boolEquiv n).symm_apply_apply b)
      right_inv := fun s => Subtype.ext ((boolEquiv n).apply_symm_apply s) }
  rw [Fintype.card_congr e]
  simp

lemma tot_coord {n : ℕ} (w : W n) :
    (tot w).1 + (tot w).2 = 2 * (bs fun i => (w i).1).card - (n : ℤ) ∧
    (tot w).1 - (tot w).2 = 2 * (bs fun i => (w i).2).card - (n : ℤ) := by
  rw [← sign_sum, ← sign_sum]
  unfold tot
  simp only [Prod.fst_sum, Prod.snd_sum, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro i hi <;> rcases w i with ⟨a,b⟩ <;> cases a <;> cases b <;> decide

lemma tot_count {n : ℕ} (z : ℤ × ℤ) (r s : ℕ)
    (hr : z.1 + z.2 = 2 * (r : ℤ) - n) (hs : z.1 - z.2 = 2 * (s : ℤ) - n) :
    mass (fun w : W n => tot w = z) = (n.choose r : ℝ) * (n.choose s : ℝ) / 4 ^ n := by
  classical
  let E : {w : W n // tot w = z} ≃ {b : Fin n → Bool // (bs b).card = r} × {b : Fin n → Bool // (bs b).card = s} :=
    { toFun := fun w => ⟨⟨fun i => (w.val i).1, by have h := (tot_coord w.val).1; rw [w.property] at h; omega⟩,
        ⟨fun i => (w.val i).2, by have h := (tot_coord w.val).2; rw [w.property] at h; omega⟩⟩
      invFun := fun b => ⟨fun i => (b.1.val i,b.2.val i), by
        have h := tot_coord (fun i => (b.1.val i,b.2.val i))
        change _ = 2 * ((bs b.1.val).card : ℤ) - n ∧ _ = 2 * ((bs b.2.val).card : ℤ) - n at h
        rw [b.1.property, b.2.property] at h
        exact Prod.ext (by omega) (by omega)⟩
      left_inv := fun w => Subtype.ext (by funext i; rfl)
      right_inv := fun b => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  rw [mass_card, Fintype.card_congr E, Fintype.card_prod, card_bs, card_bs, Nat.cast_mul]

lemma pow_even_four (k : ℕ) : (4 : ℝ) ^ (2*k) = (4^k)^2 := by rw [mul_comm 2 k, pow_mul]

lemma heat_lower (k : ℕ) : 1 / (4 * (k+1 : ℝ)) ≤ mass (fun w : W (2*k) => tot w = 0) := by
  rw [tot_count 0 k k (by simp) (by simp), pow_even_four, ← Nat.centralBinom, ← sq, ← div_pow]
  exact (C_bounds k).1

lemma choose_double (k j : ℕ) : (2*k+1).choose j ≤ 2 * k.centralBinom := by
  cases j with
  | zero => simp; have := Nat.centralBinom_pos k; omega
  | succ j =>
    rw [Nat.choose_succ_succ]
    exact (Nat.add_le_add (Nat.choose_le_centralBinom j k) (Nat.choose_le_centralBinom j.succ k)).trans_eq (by omega)

lemma frac_choose_le {n r s c : ℕ} (hr : n.choose r ≤ c) (hs : n.choose s ≤ c) :
    (n.choose r : ℝ) * (n.choose s : ℝ) / 4 ^ n ≤ (c : ℝ)^2 / 4 ^ n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sq]
  exact mul_le_mul (by exact_mod_cast hr) (by exact_mod_cast hs) (by positivity) (by positivity)

lemma heat_upper (n : ℕ) (z : ℤ × ℤ) : mass (fun w : W n => tot w = z) ≤ 2 / ((n : ℝ)+1) := by
  by_cases h : ∃ w : W n, tot w = z
  · obtain ⟨w,hw⟩ := h
    have hc := tot_coord w
    rw [hw] at hc
    rw [tot_count z _ _ hc.1 hc.2]
    generalize (bs fun i => (w i).1).card = r
    generalize (bs fun i => (w i).2).card = s
    clear hc hw w
    have hh : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    generalize n/2 = k at hh
    rcases hh with rfl | rfl
    · apply (frac_choose_le (Nat.choose_le_centralBinom r k) (Nat.choose_le_centralBinom s k)).trans
      rw [pow_even_four, ← div_pow, ← C]
      apply (C_bounds k).2.trans
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      push_cast
      linarith
    · apply (frac_choose_le (choose_double k r) (choose_double k s)).trans
      have he : ((2 * k.centralBinom : ℕ) : ℝ)^2 / 4^(2*k+1) = C k ^ 2 := by
        rw [pow_succ (4 : ℝ) (2*k), pow_even_four]
        push_cast
        unfold C
        simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
        ring
      rw [he]
      apply (C_bounds k).2.trans
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      push_cast
      linarith
  · push Not at h
    simp [mass, av, ind, h] <;> positivity

def revW {n} (w : W n) : W n := fun i => w (Fin.rev i)

lemma ps_rev {n} (w : W n) (j : ℕ) : ps (revW w) j = tot w - ps w (n - j) := by
  unfold ps tot
  rw [← sum_sub_distrib]
  rw [← Equiv.sum_comp (Fin.revPerm : Fin n ≃ Fin n) (fun i : Fin n => if (i : ℕ) < j then step (revW w i) else 0)]
  apply sum_congr rfl
  intro i hi
  have hi' : (i : ℕ) < n := i.isLt
  have h : (Fin.rev i : ℕ) < j ↔ ¬ (i : ℕ) < n - j := by simp [Fin.val_rev]; omega
  change (if (Fin.rev i : ℕ) < j then step (w (Fin.rev (Fin.rev i))) else 0) = _
  rw [Fin.rev_rev]
  by_cases h' : (i : ℕ) < n-j
  · rw [if_neg (fun hh => h.mp hh h'), if_pos h', sub_self]
  · rw [if_pos (h.mpr h'), if_neg h', sub_zero]

lemma av_rev {n} (f : W n → ℝ) : av (fun w => f (revW w)) = av f := by
  unfold av
  congr 1
  exact ((Equiv.arrowCongr Fin.revPerm (Equiv.refl (Bool × Bool))).sum_comp f)

def avoids {m : ℕ} (w : W m) (k : ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ k → ps w j ≠ 0
noncomputable def surv (k : ℕ) : ℝ := mass (fun w : W k => avoids w k)
noncomputable def uRet (k : ℕ) : ℝ := mass (fun w : W k => tot w = 0)
def lastAt {m : ℕ} (w : W m) (k : ℕ) : Prop := ps w k = 0 ∧ ∀ j, k < j → j ≤ m → ps w j ≠ 0

def firstAt {m : ℕ} (w : W m) (k : ℕ) : Prop := ps w k = 0 ∧ ∀ j, 1 ≤ j → j < k → ps w j ≠ 0

lemma mass_last {k m : ℕ} (h : k ≤ m) : mass (fun w : W m => lastAt w k) = uRet k * surv (m-k) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  apply mass_app_and
  intro u v
  have hz : ps (Fin.append u v) k = tot u := by simp [ps_app, ps_full]
  change (ps (Fin.append u v) k = 0 ∧ _) ↔ tot u = 0 ∧ avoids v b
  rw [hz]
  constructor
  · rintro ⟨hu,hh⟩
    refine ⟨hu, fun j hj hjb => ?_⟩
    have hx := hh (k+j) (by omega) (by omega)
    simpa [ps_app, ps_full u (by omega : k ≤ k+j), hu] using hx
  · rintro ⟨hu,hv⟩
    refine ⟨hu, fun j hj hjm => ?_⟩
    rw [ps_app, ps_full u hj.le, hu, zero_add]
    exact hv _ (by omega) (by omega)

lemma surv_anti : Antitone surv := by
  intro a m h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold surv
  rw [mass_app]
  apply av_mono
  intro u
  change _ ≤ ind (avoids u a)
  rw [← @av_const b (ind (avoids u a))]
  apply av_mono
  intro v
  apply ind_mono
  intro hh j hj hja
  have hle : j ≤ a+b := by omega
  have hj' : j-a = 0 := by omega
  simpa [ps_app, hj'] using hh j hj hle

lemma green_surv (m : ℕ) : (∑ k ∈ range (m+1), uRet k) * surv m ≤ 1 := by
  apply le_trans _ (mass_disj_le (range (m+1)) (fun k (w : W m) => lastAt w k) ?_)
  · rw [sum_mul]
    apply sum_le_sum
    intro k hk
    have hkm : k ≤ m := by simpa [Nat.lt_succ_iff] using mem_range.mp hk
    rw [mass_last hkm]
    exact mul_le_mul_of_nonneg_left (surv_anti (Nat.sub_le _ _)) (mass_nonneg _)
  · intro w i j hi hj h₁ h₂
    by_contra hne
    have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using mem_range.mp hi
    have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using mem_range.mp hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact h₁.2 j h hj' h₂.1
    · exact h₂.2 i h hi' h₁.1

lemma harm_sum (n : ℕ) : (∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 1)) = (harmonic n : ℝ) := by
  simp [harmonic, one_div]

lemma surv_bound (m : ℕ) : surv m ≤ 4 / Real.log ((m/2+2 : ℕ) : ℝ) := by
  let e : ℕ ↪ ℕ := ⟨fun i => 2*i, by intro a b h; change 2*a = 2*b at h; omega⟩
  have hl : Real.log ((m/2+2 : ℕ) : ℝ) / 4 ≤ ∑ k ∈ range (m+1), uRet k := by
    calc
      _ ≤ (harmonic (m/2+1) : ℝ) / 4 := by
        exact div_le_div_of_nonneg_right (log_add_one_le_harmonic (m/2+1)) (by norm_num)
      _ = ∑ k ∈ range (m/2+1), 1 / (4 * (k+1 : ℝ)) := by
        rw [← harm_sum, sum_div]
        apply sum_congr rfl
        intro i hi
        rw [div_div, mul_comm ((i : ℝ)+1)]
      _ ≤ ∑ k ∈ range (m/2+1), uRet (e k) := sum_le_sum fun k _ => heat_lower k
      _ = ∑ k ∈ (range (m/2+1)).map e, uRet k := (sum_map ..).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mass_nonneg _)
        intro i hi
        rcases mem_map.mp hi with ⟨j,hj,rfl⟩
        simp only [mem_range] at hj ⊢
        change 2*j < m+1
        omega
  have hh := (mul_le_mul_of_nonneg_right hl (mass_nonneg (fun w : W m => avoids w m))).trans (green_surv m)
  change Real.log ((m/2+2 : ℕ) : ℝ) / 4 * surv m ≤ 1 at hh
  have hp : 0 < Real.log ((m/2+2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m/2+2 by omega))
  apply (le_div_iff₀ hp).2
  linarith only [hh]

lemma split_first_imp {a b : ℕ} {u : W a} {v : W b} {z : W a}
    (hb : 0 < b)
    (h : firstAt (Fin.append u (Fin.append v z)) (a+(b+a))) :
    avoids u a ∧ avoids (revW z) a ∧ tot v = -(tot u + tot z) := by
  have hzero : tot u + (tot v + tot z) = 0 := by simpa [ps_full, tot_app] using h.1
  have hv : tot v + (tot u + tot z) = 0 := by simpa only [add_left_comm] using hzero
  refine ⟨?_, ?_, eq_neg_of_add_eq_zero_left hv⟩
  · intro j hj hja
    have hh := h.2 j hj (by omega)
    simpa [ps_app, Nat.sub_eq_zero_of_le hja] using hh
  · intro j hj hja hz
    have he := h.2 (a+b+(a-j)) (by omega) (by omega)
    have e₁ : a+b+(a-j)-a = b+(a-j) := by omega
    have e₂ : b+(a-j)-b = a-j := by omega
    rw [ps_rev, sub_eq_zero] at hz
    rw [ps_app, ps_app, e₁, e₂, ps_full u (by omega), ps_full v (by omega), ← hz] at he
    exact he hzero

lemma first_split (a b : ℕ) (hb : 0 < b) :
    mass (fun w : W (a+(b+a)) => firstAt w (a+(b+a))) ≤ (2 / ((b : ℝ)+1)) * surv a ^ 2 := by
  let c := 2 / ((b : ℝ)+1)
  change _ ≤ c * surv a ^ 2
  unfold mass
  rw [av_app]
  calc
    _ ≤ av (fun u : W a => ind (avoids u a) * (c * surv a)) := by
      apply av_mono
      intro u
      rw [av_app, av_comm]
      calc
        _ ≤ av (fun z : W a => (ind (avoids u a) * ind (avoids (revW z) a)) * c) := by
          apply av_mono
          intro z
          calc
            _ ≤ av (fun v : W b => (ind (avoids u a) * ind (avoids (revW z) a)) * ind (tot v = -(tot u + tot z))) := by
              apply av_mono
              intro v
              rw [← ind_and, ← ind_and]
              apply ind_mono
              intro h
              have hh := split_first_imp hb h
              exact ⟨⟨hh.1,hh.2.1⟩,hh.2.2⟩
            _ ≤ _ := by
              rw [av_mul]
              exact mul_le_mul_of_nonneg_left (heat_upper b _) (mul_nonneg (ind_nonneg _) (ind_nonneg _))
        _ = _ := by
          rw [av_mul_right, av_mul, av_rev (fun w : W a => ind (avoids w a))]
          change ind (avoids u a) * surv a * c = _
          ring
    _ = _ := by
      rw [av_mul_right]
      change surv a * (c * surv a) = _
      ring

lemma first_prefix {t m : ℕ} (h : t ≤ m) :
    mass (fun w : W m => firstAt w t) = mass (fun w : W t => firstAt w t) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mass_app]
  unfold mass
  congr 1
  funext u
  calc
    _ = av (fun _ : W b => ind (firstAt u t)) := by
      congr 1
      funext v
      congr 1
      apply propext
      have hz (j : ℕ) (h' : j ≤ t) : ps (Fin.append u v) j = ps u j := by simp [ps_app, Nat.sub_eq_zero_of_le h']
      simp only [firstAt, hz t le_rfl]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> refine ⟨h₁,fun j hj hjt => ?_⟩
      · simpa [hz j hjt.le] using h₂ j hj hjt
      · simpa [hz j hjt.le] using h₂ j hj hjt
    _ = _ := av_const _

lemma first_upper {t a : ℕ} (h : 3*a ≤ t) (ht : 0 < t) :
    mass (fun w : W t => firstAt w t) ≤ (6 / ((t : ℝ)+1)) * surv a ^ 2 := by
  let b := t-2*a
  have hb : 0 < b := by dsimp [b]; omega
  have he : t = a+(b+a) := by dsimp [b]; omega
  have hh := first_split a b hb
  rw [← he] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have ht' : (t : ℝ) ≤ 3*(b : ℝ) := by exact_mod_cast (show t ≤ 3*b by dsimp [b]; omega)
  linarith

lemma sum_inv_gap {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, (1 : ℝ) / ((i : ℝ) + 1)) ≤ Real.log ((b : ℝ) / a) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hf : AntitoneOn (fun x : ℝ => x⁻¹) (Set.Icc (a : ℝ) b) := by
    intro x hx y hy hxy
    simpa only [one_div] using one_div_le_one_div_of_le (ha'.trans_le hx.1) hxy
  have hi : (∫ x : ℝ in (a : ℝ)..(b : ℝ), x⁻¹) = Real.log ((b : ℝ) / a) := by
    apply integral_inv
    rw [Set.uIcc_of_le hab']
    exact fun h => (not_le_of_gt ha') h.1
  simpa [hi, one_div] using AntitoneOn.sum_le_integral_Ico hab hf

lemma short_bound {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    mass (fun w : W m => ∃ t ∈ Ico n m, firstAt w t) ≤
      (6 * (4 / Real.log (((n / 3) / 2 + 2 : ℕ) : ℝ)) ^ 2) * Real.log ((m : ℝ) / n) := by
  let d := 4 / Real.log (((n / 3) / 2 + 2 : ℕ) : ℝ)
  change _ ≤ (6*d^2) * _
  apply (mass_union (Ico n m) (fun t (w : W m) => firstAt w t)).trans
  calc
    _ ≤ ∑ t ∈ Ico n m, (6*d^2)*(1/((t : ℝ)+1)) := by
      apply sum_le_sum
      intro t ht
      have ht₁ := (mem_Ico.mp ht).1
      have ht₂ := (mem_Ico.mp ht).2
      rw [first_prefix ht₂.le]
      apply (first_upper (a := n/3) (by omega) (by omega)).trans
      have h : surv (n/3)^2 ≤ d^2 := pow_le_pow_left₀ (mass_nonneg _) (surv_bound (n/3)) 2
      calc
        _ ≤ (6/((t : ℝ)+1))*d^2 := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_gap hn hm) (by positivity)

lemma image_collision {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    (s.card : ℝ)^2 ≤ ((s.image f).card : ℝ) * (∑ i ∈ s, ∑ j ∈ s, ind (f i = f j)) := by
  classical
  let g : β → ℝ := fun z => ((s.filter fun i => f i = z).card : ℝ)
  have hsum : ∑ z ∈ s.image f, g z = (s.card : ℝ) := by
    simp only [g, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    rw [sum_fiberwise_of_maps_to (g := f) (fun i hi => mem_image_of_mem f hi)]
  have hc (i : α) : ∑ j ∈ s, ind (f i = f j) = g (f i) := by
    have h (j : α) : ind (f i = f j) = if f j = f i then 1 else 0 := by simp only [ind, @eq_comm β (f i)]
    simp only [h]
    rw [← sum_filter]
    simp [g]
  have he : (∑ i ∈ s, ∑ j ∈ s, ind (f i = f j)) = ∑ z ∈ s.image f, g z ^ 2 := by
    simp only [hc]
    rw [← sum_fiberwise_of_maps_to (g := f) (fun i hi => mem_image_of_mem f hi)]
    apply sum_congr rfl
    intro z hz
    calc
      _ = ∑ i ∈ s.filter (fun i => f i = z), g z := sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
      _ = _ := by simp [g, sq, nsmul_eq_mul]
  rw [he, ← hsum]
  exact sq_sum_le_card_mul_sum_sq

lemma summing_diffs (m i : ℕ) :
    (∑ j ∈ range m, if i ≤ j then (1 : ℝ) / ((j-i : ℕ) + 1 : ℝ) else 0) ≤ (harmonic m : ℝ) := by
  classical
  rw [← sum_filter, ← harm_sum]
  calc
    _ = ∑ j ∈ ((range m).filter fun j => i ≤ j).image (fun j => j-i), 1 / ((j : ℝ)+1) := by
      symm
      apply sum_image (f := fun j : ℕ => (1:ℝ)/((j:ℝ)+1))
      intro a ha b hb hab
      simp only [mem_coe, mem_filter, mem_range] at ha hb
      change a-i = b-i at hab
      omega
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro j hj
      rcases mem_image.mp hj with ⟨a,ha,rfl⟩
      simp only [mem_filter, mem_range] at ha ⊢
      omega

lemma eq_mass {m i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    mass (fun w : W m => ps w i = ps w j) = uRet (j-i) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hjm
  have hm : m = i + (b+c) := by omega
  rw [hm, Nat.add_sub_cancel_left]
  calc
    _ = mass (fun _ : W i => True) * mass (fun v : W (b+c) => ps v b = 0) := by
      apply mass_app_and
      intro u v
      simp only [ps_app, Nat.sub_self, Nat.add_sub_cancel_left, ps_zero, add_zero, true_and]
      rw [ps_full u le_rfl, ps_full u (by omega)]
      simp
    _ = _ := by
      rw [mass_true, one_mul]
      change _ = mass (fun v : W b => tot v = 0)
      conv_rhs => rw [← mul_one (mass (fun v : W b => tot v = 0)), ← mass_true c]
      apply mass_app_and
      intro u v
      simp [ps_app, ps_full]

noncomputable def collision {m : ℕ} (w : W m) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range m, ind (ps w i = ps w j)

lemma collision_nonneg {m} (w : W m) : 0 ≤ collision w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _

lemma collision_mean (m : ℕ) : av (collision (m := m)) ≤ 4 * (m : ℝ) * (harmonic m : ℝ) := by
  let q (i j : ℕ) := if i ≤ j then 2 * (1 / ((j-i : ℕ)+1 : ℝ)) else 0
  have hq (i j : ℕ) : 0 ≤ q i j := by unfold q; split <;> positivity
  have hs (i j : ℕ) (hij : i ≤ j) (hjm : j < m) :
      mass (fun w : W m => ps w i = ps w j) ≤ q i j := by
    rw [eq_mass hij hjm.le]
    simp only [q, if_pos hij, mul_one_div]
    exact heat_upper _ 0
  have hswap : (∑ i ∈ range m, ∑ j ∈ range m, q j i) = ∑ i ∈ range m, ∑ j ∈ range m, q i j := sum_comm
  calc
    _ = ∑ i ∈ range m, ∑ j ∈ range m, mass (fun w : W m => ps w i = ps w j) := by
      change (av fun w : W m => ∑ i ∈ range m, ∑ j ∈ range m, ind (ps w i = ps w j)) = _
      simp only [av_sum, mass]
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, (q i j + q j i) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      rcases le_total i j with hij | hji
      · exact (hs i j hij (mem_range.mp hj)).trans (le_add_of_nonneg_right (hq j i))
      · rw [mass_congr (fun _ => eq_comm)]
        exact (hs j i hji (mem_range.mp hi)).trans (le_add_of_nonneg_left (hq i j))
    _ = 2 * (∑ i ∈ range m, ∑ j ∈ range m, q i j) := by simp only [sum_add_distrib, hswap]; ring
    _ ≤ 2 * (∑ _i ∈ range m, 2 * (harmonic m : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro i hi
      have h (j : ℕ) : q i j = 2 * (if i ≤ j then (1 : ℝ) / ((j-i : ℕ)+1 : ℝ) else 0) := by
        by_cases hh : i ≤ j <;> simp [q, hh]
      simp only [h, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (summing_diffs m i) (by norm_num)
    _ = _ := by simp [nsmul_eq_mul]; ring

def rangeCount {m : ℕ} (w : W m) : ℕ := ((range m).image (ps w)).card

lemma long_bound (n : ℕ) {m : ℕ} (hm : 0 < m) :
    mass (fun w : W m => rangeCount w ≤ n+1) ≤
      4 * ((n : ℝ)+1) * (1+Real.log (m : ℝ)) / m := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ (((n : ℝ)+1)/(m : ℝ)^2) * av (collision (m := m)) := by
      rw [← av_mul]
      apply av_mono
      intro w
      by_cases h : rangeCount w ≤ n+1
      · have hc := image_collision (range m) (ps w)
        change (↑((range m).card) : ℝ)^2 ≤ (rangeCount w : ℝ) * collision w at hc
        rw [card_range] at hc
        have h' : (rangeCount w : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast h
        rw [show ind (rangeCount w ≤ n+1) = 1 by simp [ind,h], div_mul_eq_mul_div]
        apply (le_div_iff₀ (by positivity)).2
        simpa only [one_mul] using hc.trans (mul_le_mul_of_nonneg_right h' (collision_nonneg w))
      · have hh := mul_nonneg (show 0 ≤ ((n : ℝ)+1)/(m : ℝ)^2 by positivity) (collision_nonneg w)
        simpa only [ind, if_neg h] using hh
    _ ≤ (((n : ℝ)+1)/(m : ℝ)^2) * (4*(m : ℝ)*(1+Real.log (m : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (collision_mean m).trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) (by positivity))
    _ = _ := by field_simp

lemma step_mem (b : Bool × Bool) : step b ∈ nearestNeighborSteps := by
  rcases b with ⟨a,b⟩; cases a <;> cases b <;> decide

lemma step_surj {z : ℤ × ℤ} (h : z ∈ nearestNeighborSteps) : ∃ b, step b = z := by
  simp only [nearestNeighborSteps, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨(true,true), rfl⟩
  · exact ⟨(false,false), rfl⟩
  · exact ⟨(true,false), rfl⟩
  · exact ⟨(false,true), rfl⟩

lemma steps_nonempty : nearestNeighborSteps.Nonempty := by simp [nearestNeighborSteps]

noncomputable def stepLaw := (PMF.uniformOfFinset nearestNeighborSteps steps_nonempty).toMeasure

instance : IsProbabilityMeasure stepLaw := by unfold stepLaw; infer_instance

instance : IsProbabilityMeasure walkMeasure := by
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => stepLaw))
  infer_instance

lemma stepLaw_apply (b) : stepLaw {step b} = (4 : ℝ≥0∞)⁻¹ := by
  unfold stepLaw
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFinset_apply_of_mem _ (step_mem b)]
  have h : nearestNeighborSteps.card = 4 := by decide
  rw [h]
  norm_num

lemma ae_steps : ∀ᵐ ω ∂walkMeasure, ∀ i, ω i ∈ nearestNeighborSteps := by
  apply eventually_countable_forall.mpr
  intro i
  have h : stepLaw ((nearestNeighborSteps : Set (ℤ × ℤ))ᶜ) = 0 := by
    unfold stepLaw
    rw [PMF.toMeasure_uniformOfFinset_apply _ _ (nearestNeighborSteps.finite_toSet.measurableSet.compl)]
    simp
  have he : MeasurePreserving (fun ω : ℕ → ℤ × ℤ => ω i) walkMeasure stepLaw :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) i
  apply ae_iff.2
  change walkMeasure ((fun ω : ℕ → ℤ × ℤ => ω i) ⁻¹' ((nearestNeighborSteps : Set (ℤ × ℤ))ᶜ)) = 0
  rw [he.measure_preimage (nearestNeighborSteps.finite_toSet.measurableSet.compl.nullMeasurableSet)]
  exact h

def cyl {n : ℕ} (w : W n) : Set (ℕ → ℤ × ℤ) := {ω | ∀ i : Fin n, ω i = step (w i)}

lemma cyl_real {n} (w : W n) : walkMeasure.real (cyl w) = (4 ^ n : ℝ)⁻¹ := by
  classical
  let s : ℕ → Set (ℤ × ℤ) := fun i => if h : i < n then {step (w ⟨i,h⟩)} else Set.univ
  have hs : cyl w = Set.pi (↑(range n)) s := by
    ext ω
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, mem_coe, mem_range]
    constructor
    · intro h i hi
      simpa [s, hi] using h ⟨i, hi⟩
    · intro h i
      simpa [s, i.isLt] using h i i.isLt
  rw [measureReal_def, hs]
  change (Measure.infinitePi (fun _ : ℕ => stepLaw) _).toReal = _
  rw [Measure.infinitePi_pi _ (fun i hi => by simp [s, mem_range.mp hi])]
  have hp : (∏ i ∈ range n, stepLaw (s i)) = ((4 : ℝ≥0∞)⁻¹) ^ n := by
    calc
      _ = ∏ _i ∈ range n, (4 : ℝ≥0∞)⁻¹ := by
        apply prod_congr rfl
        intro i hi
        simpa [s, mem_range.mp hi] using stepLaw_apply (w ⟨i, mem_range.mp hi⟩)
      _ = _ := by simp
  rw [hp, ENNReal.toReal_pow, ENNReal.toReal_inv, ← inv_pow]
  congr 2

lemma lift_bound {n} (p : W n → Prop) (A : Set (ℕ → ℤ × ℤ))
    (h : ∀ w, ∀ ω ∈ cyl w, ω ∈ A → p w) : walkMeasure.real A ≤ mass p := by
  classical
  let s : Finset (W n) := univ.filter p
  let G : Set (ℕ → ℤ × ℤ) := {ω | ∀ i, ω i ∈ nearestNeighborSteps}
  have hg : (A ∩ G : Set _) =ᵐ[walkMeasure] A := ae_steps.mono fun ω hw => by
    apply propext
    change ω ∈ A ∩ G ↔ ω ∈ A
    simp [G, hw]
  rw [← measureReal_congr hg]
  calc
    _ ≤ walkMeasure.real (⋃ w ∈ s, cyl w) := by
      apply measureReal_mono _ (measure_ne_top _ _)
      rintro ω ⟨hA,hG⟩
      have hex : ∀ i : Fin n, ∃ b, step b = ω i := fun i => step_surj (hG i)
      choose w hw using hex
      have hc : ω ∈ cyl w := fun i => (hw i).symm
      exact Set.mem_iUnion₂.mpr ⟨w, by simp [s, h w ω hc hA], hc⟩
    _ ≤ ∑ w ∈ s, walkMeasure.real (cyl w) := measureReal_biUnion_finset_le _ _
    _ = _ := by
      simp only [cyl_real, mass, av, ind, div_eq_mul_inv, s]
      rw [sum_filter, sum_mul]
      exact sum_congr rfl fun w _ => by by_cases hw : p w <;> simp [hw]

lemma ps_cyl {n} {w : W n} {ω} (hw : ω ∈ cyl w) {t} (ht : t ≤ n) :
    ps w t = position t ω := by
  classical
  have hh (i : Fin n) : step (w i) = ω i := (hw i).symm
  unfold ps position
  simp only [hh]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < t then ω i else 0), ← sum_filter]
  congr 1
  ext i
  simp only [mem_range, mem_filter]
  omega

lemma excursion_extract {ω : ℕ → ℤ × ℤ} {n : ℕ} (h : excursionRange ω = (n : ℕ∞)) :
    ∃ t : ℕ, (firstReturn ω = (t : ℕ∞)) ∧ 1 ≤ t ∧ position t ω = 0 ∧
       (∀ j, 1 ≤ j → j < t → position j ω ≠ 0) ∧
       ((Ico 1 t).image (fun k => position k ω)).card = n := by
  have ht : firstReturn ω ≠ ⊤ := by
    intro he
    simp [excursionRange, he] at h
  let t := (firstReturn ω).toNat
  have he : (t : ℕ∞) = firstReturn ω := ENat.natCast_toNat ht
  have h1 : (1 : ℕ∞) ≤ firstReturn ω := le_hittingAfter ω
  have hm : position (firstReturn ω).untopA ω ∈ ({0} : Set (ℤ × ℤ)) := hittingAfter_mem_set_of_ne_top ht
  rw [← he] at hm
  change position t ω = 0 at hm
  refine ⟨t, he.symm, ?_, hm, ?_, ?_⟩
  · rw [← he] at h1; exact_mod_cast h1
  · intro j hj hjt hj0
    have hh : firstReturn ω ≤ (j : ℕ∞) := hittingAfter_le_of_mem hj (Set.mem_singleton_iff.mpr hj0)
    rw [← he] at hh
    exact (not_le_of_gt hjt) (by exact_mod_cast hh)
  · simpa [excursionRange, ht, t] using h

lemma range_bound {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    walkMeasure.real {ω | excursionRange ω = (n : ℕ∞)} ≤
      (6 * (4 / Real.log (((n / 3) / 2 + 2 : ℕ) : ℝ)) ^ 2) * Real.log ((m : ℝ) / n) +
      4 * ((n : ℝ) + 1) * (1 + Real.log (m : ℝ)) / m := by
  let A : Set (ℕ → ℤ × ℤ) := {ω | excursionRange ω = (n : ℕ∞) ∧ firstReturn ω < (m : ℕ∞)}
  let B : Set (ℕ → ℤ × ℤ) := {ω | excursionRange ω = (n : ℕ∞) ∧ (m : ℕ∞) ≤ firstReturn ω}
  have hAB : {ω | excursionRange ω = (n : ℕ∞)} ⊆ A ∪ B := by
    intro ω h
    exact (lt_or_ge (firstReturn ω) (m : ℕ∞)).imp (fun hh => ⟨h,hh⟩) (fun hh => ⟨h,hh⟩)
  apply (measureReal_mono hAB (measure_ne_top walkMeasure _)).trans
  apply (measureReal_union_le A B).trans
  apply add_le_add
  · apply le_trans _ (short_bound hn hm)
    apply lift_bound
    rintro w ω hw ⟨hR,hM⟩
    obtain ⟨t,ht,h1,h0,havoid,hcard⟩ := excursion_extract hR
    rw [ht] at hM
    have htm : t < m := by exact_mod_cast hM
    have hnt : n ≤ t := by
      have hle := card_image_le (s := Ico 1 t) (f := fun k => position k ω)
      rw [hcard, Nat.card_Ico] at hle
      omega
    refine ⟨t,mem_Ico.mpr ⟨hnt,htm⟩,⟨?_,?_⟩⟩
    · rw [ps_cyl hw htm.le, h0]
    · intro j hj hjt
      rw [ps_cyl hw (by omega)]
      exact havoid j hj hjt
  · apply le_trans _ (long_bound n (hn.trans_le hm))
    apply lift_bound
    rintro w ω hw ⟨hR,hM⟩
    obtain ⟨t,ht,h1,h0,havoid,hcard⟩ := excursion_extract hR
    rw [ht] at hM
    have hmt : m ≤ t := by exact_mod_cast hM
    have hsub : (range m).image (ps w) ⊆ insert 0 ((Ico 1 t).image (fun k => position k ω)) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have him := mem_range.mp hi
      by_cases hi0 : i = 0
      · simp [hi0]
      · apply mem_insert_of_mem
        exact mem_image.mpr ⟨i, mem_Ico.mpr ⟨by omega, by omega⟩, (ps_cyl hw him.le).symm⟩
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans_eq (by rw [hcard]))

lemma finalBound (n : ℕ) (hn : 0 < n) (hx : 12 ≤ Real.log (n : ℝ))
    (hy : 1 ≤ Real.log (Real.log (n : ℝ))) :
    walkMeasure.real {ω | excursionRange ω = (n : ℕ∞)} ≤
      4000 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ^ 2) := by
  let x := Real.log (n : ℝ)
  let y := Real.log x
  let k := ⌈x⌉₊
  let m := n * k^4
  let L := Real.log (((n / 3) / 2 + 2 : ℕ) : ℝ)
  have hx' : 0 < x := by dsimp [x]; linarith
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hy' : 1 ≤ y := hy
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : x ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ 2*x := by
    have h' := Nat.ceil_lt_add_one (a := x) hx'.le
    change (k : ℝ) < x+1 at h'
    linarith
  have hk0 : 0 < (k : ℝ) := hx'.trans_le hk
  have hk1 : 1 ≤ k := by exact_mod_cast hx1.trans hk
  have hm : n ≤ m := by
    simpa [m] using Nat.mul_le_mul_left n (one_le_pow₀ hk1 : 1 ≤ k^4)
  have hkN : k ≤ n := by
    apply Nat.ceil_le.mpr
    have hh := Real.log_le_sub_one_of_pos hn'
    dsimp [x]
    linarith
  have hL : x ≤ Real.log 6 + L := by
    have he : (n : ℝ) ≤ 6 * (((n / 3) / 2 + 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 6 * (n/3/2+2) by omega)
    have hh := Real.log_le_log hn' he
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    exact hh
  have hL' : x/2 ≤ L := by
    have h6 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<6 by norm_num)]
    change 12 ≤ x at hx
    linarith
  have hLp : 0 < L := by linarith
  have hquot : 4/L ≤ 8/x := by
    apply (div_le_div_iff₀ hLp hx').2
    linarith
  have he : (m : ℝ) = (n : ℝ) * (k : ℝ)^4 := by simp [m]
  have hmp : 0 < (m : ℝ) := by rw [he]; positivity
  have hlog : Real.log ((m : ℝ) / n) = 4 * Real.log (k : ℝ) := by
    rw [he, mul_div_cancel_left₀ _ hn'.ne', Real.log_pow]
    norm_num
  have hlk : Real.log (k : ℝ) ≤ y + 1 := by
    have hh := Real.log_le_log hk0 hk2
    rw [Real.log_mul (by norm_num) hx'.ne'] at hh
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    change Real.log (k : ℝ) ≤ Real.log 2 + y at hh
    linarith
  have hlog' : Real.log ((m : ℝ) / n) ≤ 8*y := by rw [hlog]; linarith
  have hlog0 : 0 ≤ Real.log ((m : ℝ) / n) := by
    apply Real.log_nonneg
    exact (le_div_iff₀ hn').2 (by simp; exact_mod_cast hm)
  have hlm : Real.log (m : ℝ) ≤ 5*x := by
    rw [he, Real.log_mul hn'.ne' (pow_ne_zero _ hk0.ne'), Real.log_pow]
    have h' := Real.log_le_log hk0 (show (k : ℝ) ≤ n by exact_mod_cast hkN)
    change _ ≤ x at h'
    norm_num
    change x + 4 * Real.log (k : ℝ) ≤ 5*x
    linarith
  have hshort : (6*(4/L)^2) * Real.log ((m : ℝ)/n) ≤ 3072 * (y / x^2) := by
    calc
      _ ≤ (6*(8/x)^2)*(8*y) := by
        apply mul_le_mul _ hlog' hlog0 (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hquot _) (by norm_num)
      _ = _ := by ring
  have hlong : 4*((n : ℝ)+1)*(1+Real.log (m : ℝ))/m ≤ 48 * (y/x^2) := by
    have hsum : 0 ≤ 1 + Real.log (m : ℝ) := by
      have hm1 : 1 ≤ (m : ℝ) := hn1.trans (by exact_mod_cast hm)
      linarith [Real.log_nonneg hm1]
    have hh : 4*((n : ℝ)+1)*(1+Real.log (m : ℝ)) ≤ 48*(n : ℝ)*x := by
      calc
        _ ≤ (4*(2*(n : ℝ)))*(6*x) := by
          apply mul_le_mul _ _ hsum (by positivity) <;> linarith
        _ = _ := by ring
    calc
      _ ≤ (48 * (n : ℝ)*x) / m := div_le_div_of_nonneg_right hh hmp.le
      _ = (48*x)/(k : ℝ)^4 := by rw [he]; field_simp
      _ ≤ (48*x)/x^4 := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hx'.le hk _)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hx_y : 1 ≤ y*x := by nlinarith only [hx1, hy', mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hx1)]
        have hh' := mul_nonneg (show 0 ≤ 48*x^3 by positivity) (sub_nonneg.mpr hx_y)
        nlinarith only [hh']
  have h' := range_bound hn hm
  change _ ≤ 6 * (4 / L)^2 * Real.log ((m : ℝ)/n) + 4*((n : ℝ)+1)*(1+Real.log (m : ℝ))/m at h'
  change _ ≤ 4000*(y/x^2)
  have hyx : 0 ≤ y/x^2 := div_nonneg (by linarith) (sq_nonneg _)
  linarith only [h', hlong, hshort, hyx]

end OMA.S_mo_499047

open OMA.S_mo_499047 in
theorem OMA.solution : type_of% @OMA.S_mo_499047.main := by
  apply Asymptotics.IsBigO.of_bound 4000
  have h₁ : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop := Real.tendsto_log_atTop.comp h₁
  filter_upwards [eventually_gt_atTop (0 : ℕ), h₁.eventually (eventually_ge_atTop (12 : ℝ)),
    h₂.eventually (eventually_ge_atTop (1 : ℝ))] with n hn hx hy
  have h : 0 ≤ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)^2 :=
    div_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hy) (sq_nonneg _)
  simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, abs_of_nonneg h] using finalBound n hn hx hy
