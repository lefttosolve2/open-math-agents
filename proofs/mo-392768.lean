import OMAStatements.S_mo_392768

namespace Proof_S_mo_392768

open Finset Filter
open scoped BigOperators Topology
open Real Equiv
open OMA.S_mo_392768

noncomputable def av {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

lemma aa {α : Type*} [Fintype α] (f g : α → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  simp [av, sum_add_distrib, add_div]

lemma asb {α : Type*} [Fintype α] (f g : α → ℝ) :
    av (fun x => f x - g x) = av f - av g := by
  simp [av, sum_sub_distrib, sub_div]

lemma asc {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    av (fun x => c * f x) = c * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]

lemma ale {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma apr {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : ι → α → ℝ) :
    av (fun x : ι → α => ∏ i, f i (x i)) = ∏ i, av (f i) := by
  classical
  unfold av
  rw [Fintype.card_fun, Nat.cast_pow, prod_div_distrib]
  simp only [prod_const, card_univ]
  congr 1
  simpa using (Finset.sum_prod_piFinset (univ : Finset α) f)

abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

def en (x : Bool) : ℝ := if x then 2 else 0

def tl (t : ℝ) (x : Bool) : ℝ := if x then 1 + t else 1 - t

noncomputable def tm {n : ℕ} (σ : Perm (Fin n)) (M : Mat n) : ℝ :=
  ∏ i, en (M i (σ i))

noncomputable def sc (n : ℕ) (M : Mat n) : ℝ :=
  av (fun σ : Perm (Fin n) => tm σ M)

noncomputable def px (n : ℕ) (M : Mat n) : ℝ :=
  ∏ i, ∏ j, tl (1 / (n : ℝ)) (M i j)

lemma seq (n : ℕ) (M : Mat n) :
    sc n M = (2 : ℝ)^n * (perm n M : ℝ) / n.factorial := by
  unfold sc av perm
  simp only [Fintype.card_perm, Fintype.card_fin, Nat.cast_sum, Nat.cast_prod, mul_sum]
  congr 1
  apply sum_congr rfl
  intro σ _
  have h : (∏ _ : Fin n, (2 : ℝ)) = 2 ^ n := by simp
  rw [tm, ← h, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases M i (σ i) <;> norm_num [en]

lemma plf (n : ℕ) (M : Mat n) : perm n M ≤ n.factorial := by
  unfold perm
  have h : (∑ _ : Perm (Fin n), (1 : ℕ)) = n.factorial := by
    simp [Fintype.card_perm]
  rw [← h]
  apply sum_le_sum
  intro σ _
  simp only [Fintype.prod_boole]
  split <;> omega

lemma aep {n : ℕ} (u v : Fin n) :
    av (fun r : Fin n → Bool => en (r u) * en (r v)) =
      if u = v then 2 else 1 := by
  classical
  let f (j : Fin n) (x : Bool) : ℝ :=
    (if j = u then en x else 1) * (if j = v then en x else 1)
  have hf (r : Fin n → Bool) : (∏ j, f j (r j)) = en (r u) * en (r v) := by
    simp only [f, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  rw [show (fun r : Fin n → Bool => en (r u) * en (r v)) =
    (fun r => ∏ j, f j (r j)) from funext fun r => (hf r).symm, apr f]
  by_cases h : u = v
  · subst v
    have hg (j : Fin n) : av (f j) = if j = u then 2 else 1 := by
      by_cases hj : j = u <;> simp [av, f, hj, en]
    simp [hg]
  · have hg (j : Fin n) : av (f j) = 1 := by
      by_cases h₁ : j = u <;> by_cases h₂ : j = v <;>
        simp_all [av, f, en]
    simp [hg, h]

lemma aet {n : ℕ} (u : Fin n) (t : ℝ) :
    av (fun r : Fin n → Bool => en (r u) * ∏ j, tl t (r j)) = 1 + t := by
  classical
  let f (j : Fin n) (x : Bool) : ℝ := (if j = u then en x else 1) * tl t x
  have hf (r : Fin n → Bool) : (∏ j, f j (r j)) = en (r u) * ∏ j, tl t (r j) := by
    simp only [f, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  have hg (j : Fin n) : av (f j) = if j = u then 1 + t else 1 := by
    by_cases hj : j = u <;> simp [av, f, hj, en, tl]
  rw [show (fun r : Fin n → Bool => en (r u) * ∏ j, tl t (r j)) =
    (fun r => ∏ j, f j (r j)) from funext fun r => (hf r).symm, apr f]
  simp_rw [hg]
  simp

lemma ats (t : ℝ) : av (fun x : Bool => tl t x * tl t x) = 1 + t^2 := by
  simp [av, tl]
  ring

/- A shared en contributes a factor of two to the joint moment. -/
lemma atp {n : ℕ} (σ τ : Perm (Fin n)) :
    av (fun M => tm σ M * tm τ M) =
      (2 : ℝ)^((univ.filter fun i => σ i = τ i).card) := by
  classical
  simp only [tm, ← prod_mul_distrib]
  rw [apr (fun (i : Fin n) (r : Fin n → Bool) => en (r (σ i)) * en (r (τ i)))]
  simp_rw [aep]
  simp only [Finset.prod_ite, prod_const, one_pow, mul_one]

lemma atr {n : ℕ} (σ : Perm (Fin n)) :
    av (fun M => tm σ M * px n M) = (1 + 1 / (n : ℝ))^n := by
  simp only [tm, px, ← prod_mul_distrib]
  rw [apr (fun (i : Fin n) (r : Fin n → Bool) => en (r (σ i)) * ∏ j, tl (1 / (n : ℝ)) (r j))]
  simp [aet]

lemma aps (n : ℕ) :
    av (fun M => px n M ^ 2) = (1 + 1 / ((n*n : ℕ) : ℝ))^(n*n) := by
  simp only [pow_two, px, ← prod_mul_distrib]
  let f (_j : Fin n) (x : Bool) := tl (1 / (n : ℝ)) x * tl (1 / (n : ℝ)) x
  change (av fun M : Mat n => ∏ i, ∏ j, f j (M i j)) = _
  rw [apr (fun (_i : Fin n) (r : Fin n → Bool) => ∏ j, f j (r j))]
  simp_rw [apr f]
  simp [f, ats, ← pow_mul, pow_two]

lemma cf {n : ℕ} (s : Finset (Fin n)) :
    (univ.filter fun τ : Perm (Fin n) => ∀ i ∈ s, τ i = i).card =
      (n - s.card).factorial := by
  classical
  let p (i : Fin n) := i ∉ s
  have preserve (τ : Perm (Fin n)) (h : ∀ i ∈ s, τ i = i) :
      ∀ i, p (τ i) ↔ p i := by
    intro i
    have h' : τ i ∈ s ↔ i ∈ s := by
      constructor
      · intro hi
        have he : τ (τ i) = τ i := h _ hi
        exact τ.injective he ▸ hi
      · intro hi
        rwa [h _ hi]
    exact not_congr h'
  let e : {τ : Perm (Fin n) // ∀ i ∈ s, τ i = i} ≃ Perm (Subtype p) :=
    { toFun := fun τ => τ.val.subtypePerm (preserve τ.val τ.property)
      invFun := fun τ => ⟨Perm.ofSubtype τ, fun i hi =>
        Perm.ofSubtype_apply_of_not_mem _ (by simpa [p] using hi)⟩
      left_inv := by
        intro τ
        apply Subtype.ext
        exact Perm.ofSubtype_subtypePerm _ (fun i hi => fun hs => hi (τ.property i hs))
      right_inv := by
        intro τ
        apply Equiv.ext
        intro i
        apply Subtype.ext
        exact Perm.ofSubtype_apply_of_mem τ i.property }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm]
  congr 1
  simp [p, Fintype.card_subtype_compl]

/- Count subsets of agreement positions by first choosing the positions to fix. -/
lemma sf (n : ℕ) :
    ∑ τ : Perm (Fin n), (2 : ℝ)^((univ.filter fun i => τ i = i).card) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (n-k).factorial := by
  classical
  let T (τ : Perm (Fin n)) := univ.filter fun i => τ i = i
  have h (τ : Perm (Fin n)) :
      (2 : ℝ)^(T τ).card = ∑ s ∈ (univ : Finset (Fin n)).powerset,
        if ∀ i ∈ s, τ i = i then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have he : ((univ : Finset (Fin n)).powerset.filter fun s => ∀ i ∈ s, τ i = i) =
        (T τ).powerset := by
      ext s
      simp [T, Finset.subset_iff]
    rw [he, card_powerset, Nat.cast_pow]
    norm_num
  calc
    _ = ∑ τ : Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset,
        if ∀ i ∈ s, τ i = i then (1 : ℝ) else 0 := sum_congr rfl (fun τ _ => h τ)
    _ = _ := ?_
  rw [sum_comm]
  have hs (s : Finset (Fin n)) :
      (∑ τ : Perm (Fin n), if ∀ i ∈ s, τ i = i then (1 : ℝ) else 0) =
        (n-s.card).factorial := by
    rw [← sum_filter]
    simp [cf]
  calc
    _ = ∑ s ∈ (univ : Finset (Fin n)).powerset, ((n-s.card).factorial : ℝ) :=
      sum_congr rfl (fun s _ => hs s)
    _ = _ := by
      rw [Finset.sum_powerset]
      simp only [card_univ, Fintype.card_fin]
      apply sum_congr rfl
      intro k _
      rw [Finset.sum_powersetCard k univ (fun i => ((n-i).factorial : ℝ))]
      simp [nsmul_eq_mul]

lemma sa (n : ℕ) (σ : Perm (Fin n)) :
    ∑ τ : Perm (Fin n), (2 : ℝ)^((univ.filter fun i => σ i = τ i).card) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (n-k).factorial := by
  classical
  rw [← sf]
  let e : Perm (Fin n) ≃ Perm (Fin n) := Equiv.mulLeft σ⁻¹
  refine Fintype.sum_equiv e _ _ (fun τ => ?_)
  congr 2
  ext i
  simp only [mem_filter, mem_univ, true_and]
  change σ i = τ i ↔ σ.symm (τ i) = i
  rw [Equiv.symm_apply_eq]
  exact eq_comm

lemma acm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  simp only [av, ← sum_div, div_div]
  rw [sum_comm, mul_comm]

lemma asq (n : ℕ) :
    av (fun M => sc n M ^ 2) = ∑ k ∈ range (n + 1), (1 : ℝ) / k.factorial := by
  classical
  have hc : (Fintype.card (Perm (Fin n)) : ℝ) = n.factorial := by
    simp [Fintype.card_perm]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h (M : Mat n) :
      sc n M ^ 2 = av (fun σ => av (fun τ => tm σ M * tm τ M)) := by
    simp_rw [asc]
    change sc n M ^ 2 = av (fun σ => tm σ M * sc n M)
    simp_rw [mul_comm (tm _ M) (sc n M), asc]
    rw [pow_two]
    rfl
  simp_rw [h]
  rw [acm]
  have hw (σ : Perm (Fin n)) :
      (av fun M => av (fun τ => tm σ M * tm τ M)) =
        av (fun τ : Perm (Fin n) => (2 : ℝ)^((univ.filter fun i => σ i = τ i).card)) := by
    rw [acm]
    simp_rw [atp]
  simp_rw [hw]
  have h' (σ : Perm (Fin n)) :
      av (fun τ : Perm (Fin n) => (2 : ℝ)^((univ.filter fun i => σ i = τ i).card)) =
        ∑ k ∈ range (n + 1), (1 : ℝ) / k.factorial := by
    rw [av, hc, sa, sum_div]
    apply sum_congr rfl
    intro k hk
    have hf : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hk))
    apply (div_eq_div_iff hn (by exact_mod_cast k.factorial_ne_zero)).2
    linarith only [show (n.choose k : ℝ) * (n-k).factorial * k.factorial = n.factorial by
      rw [mul_right_comm, hf]]
  simp_rw [h']
  simp only [av, sum_const, card_univ, nsmul_eq_mul, hc, mul_comm (n.factorial : ℝ),
    mul_div_cancel_right₀ _ hn]

lemma asp (n : ℕ) :
    av (fun M => sc n M * px n M) = (1 + 1 / (n : ℝ))^n := by
  have hp : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 := by
    simp [Fintype.card_perm, Nat.factorial_ne_zero]
  calc
    av (fun M => sc n M * px n M) =
        av (fun M => av (fun σ => px n M * tm σ M)) := by
      simp_rw [asc, sc, mul_comm]
    _ = _ := by
      rw [acm]
      simp_rw [mul_comm (px n _), atr]
      simp only [av, sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card _ : ℝ),
        mul_div_cancel_right₀ _ hp]

/- The three second moments converge to the same exponential series. -/
lemma error_tendsto : Tendsto (fun n => av (fun M => (sc n M - px n M)^2))
    atTop (𝓝 0) := by
  have hh := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← exp_eq_exp_ℝ] at hh
  simp only [one_pow] at hh
  have h₁ : Tendsto (fun n => ∑ k ∈ range (n+1), (1 : ℝ) / k.factorial)
      atTop (𝓝 (exp 1)) :=
    hh.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
  have h₂ := tendsto_one_add_div_pow_exp 1
  have h₃ : Tendsto (fun n : ℕ => n*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_self n) tendsto_id
  have he (n : ℕ) : av (fun M => (sc n M - px n M)^2) =
      (∑ k ∈ range (n+1), (1 : ℝ) / k.factorial) +
        (1 + 1 / ((n*n : ℕ) : ℝ))^(n*n) - 2*(1 + 1/(n : ℝ))^n := by
    simp_rw [sub_sq, aa, asb, mul_assoc, asc, asq,
      aps, asp]
    ring
  simp_rw [he]
  have ht := (h₁.add (h₂.comp h₃)).sub (h₂.const_mul 2)
  rw [show exp 1 + exp 1 - 2 * exp 1 = 0 by ring] at ht
  exact ht

def ons {n : ℕ} (M : Mat n) : Finset (Fin n × Fin n) :=
  univ.filter fun e => M e.1 e.2

def matOf {n : ℕ} (s : Finset (Fin n × Fin n)) : Mat n :=
  fun i j => decide ((i,j) ∈ s)

lemma ones_matOf {n : ℕ} (s : Finset (Fin n × Fin n)) : ons (matOf s) = s := by
  ext e
  simp [ons, matOf]

lemma matOf_ones {n : ℕ} (M : Mat n) : matOf (ons M) = M := by
  funext i j
  cases h : M i j <;> simp [matOf, ons, h]

noncomputable def ind {α : Type*} (P : α → Prop) (x : α) : ℝ :=
  open Classical in
  if P x then 1 else 0

noncomputable def ms {α : Type*} [Fintype α] (P : α → Prop) : ℝ :=
  av (ind P)

open Classical in
lemma mec {α : Type*} [Fintype α] (P : α → Prop) :
    ms P = ((univ.filter P).card : ℝ) / Fintype.card α := by
  unfold ms av ind
  rw [Finset.sum_boole]

lemma cmat (n : ℕ) : Fintype.card (Mat n) = 2^(n*n) := by
  simp [← pow_mul]

noncomputable def bm (N k : ℕ) : ℝ := (N.choose k : ℝ) / (2 : ℝ)^N

lemma mno (n k : ℕ) :
    ms (fun M : Mat n => (ons M).card = k) = bm (n*n) k := by
  classical
  rw [mec, cmat, Nat.cast_pow, Nat.cast_ofNat, bm]
  congr 2
  rw [← show ((univ : Finset (Fin n × Fin n)).card) = n*n by simp, ← card_powersetCard]
  apply card_bij' (fun M _ => ons M) (fun s _ => matOf s)
  · intro M hM
    simpa using hM
  · intro s hs
    simpa [ones_matOf] using hs
  · intro M _
    exact matOf_ones M
  · intro s _
    exact ones_matOf s

noncomputable def q (n : ℕ) : ℝ := (1 + 1/(n : ℝ)) / (1 - 1/(n : ℝ))

noncomputable def ct (n : ℕ) : ℝ :=
  (1 + 1/(n : ℝ))^(n*n/2) * (1 - 1/(n : ℝ))^(n*n - n*n/2)

lemma peq {n : ℕ} (M : Mat n) :
    px n M = (1 + 1/(n : ℝ))^(ons M).card *
      (1 - 1/(n : ℝ))^(n*n - (ons M).card) := by
  classical
  rw [px, ← Finset.prod_product']
  simp only [univ_product_univ, tl, Finset.prod_ite, prod_const]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n)))
    (fun e => M e.1 e.2 = true)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at h
  simp only [ons]
  rw [show (univ.filter fun e : Fin n × Fin n => ¬M e.1 e.2 = true).card =
    n*n-(ons M).card by unfold ons; omega]
  rfl

lemma pc {n j : ℕ} (hn : 2 ≤ n) (hj : n*n/2+j ≤ n*n)
    (M : Mat n) (hM : (ons M).card = n*n/2+j) :
    px n M = ct n * q n ^ j := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h0 : (1 - 1/(n : ℝ)) ≠ 0 := by
    have : 1/(n : ℝ) < 1 := (div_lt_iff₀ (by positivity)).2 (by simpa using hn')
    linarith
  rw [peq, hM, ct, q, div_pow, pow_add]
  rw [← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero j h0)).2
  let B : ℝ := 1-1/(n : ℝ)
  rw [mul_assoc (_ ^ (n*n/2) * _ ^ j), ← pow_add (a := B),
    show n*n-(n*n/2+j)+j = n*n-n*n/2 by omega]
  ring

noncomputable def cm (m : ℕ) : ℝ := (Nat.centralBinom m : ℝ) / (4 : ℝ)^m

lemma cms (m : ℕ) : 1 ≤ (4 * (m : ℝ) + 1) * cm m ^ 2 := by
  induction m with
  | zero => norm_num [cm]
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have he : ((m : ℝ) + 1) * Nat.centralBinom (m+1) =
        2 * (2 * (m : ℝ) + 1) * Nat.centralBinom m := by exact_mod_cast h
    have hr : cm (m+1) * (2*(m : ℝ)+2) =
        cm m * (2*(m : ℝ)+1) := by
      unfold cm
      rw [pow_succ]
      field_simp
      nlinarith only [he]
    have hs : cm (m+1)^2 * (2*(m : ℝ)+2)^2 =
        cm m^2 * (2*(m : ℝ)+1)^2 := by
      rw [← mul_pow, hr, mul_pow]
    have hd : 0 < (2*(m : ℝ)+2)^2 := by positivity
    apply le_of_mul_le_mul_right _ hd
    push_cast
    calc
      1 * (2*(m : ℝ)+2)^2 ≤
          ((4*(m : ℝ)+1)*cm m^2) * (2*(m : ℝ)+2)^2 :=
        mul_le_mul_of_nonneg_right ih hd.le
      _ ≤ (4*((m : ℝ)+1)+1) * (cm m^2 * (2*(m : ℝ)+1)^2) := by
        have hh : (4*(m : ℝ)+1) * (2*(m : ℝ)+2)^2 ≤
            (4*((m : ℝ)+1)+1)*(2*(m : ℝ)+1)^2 := by ring_nf; norm_num
        calc
          _ = ((4*(m : ℝ)+1)*(2*(m : ℝ)+2)^2) * cm m^2 := by ring
          _ ≤ ((4*((m : ℝ)+1)+1)*(2*(m : ℝ)+1)^2) * cm m^2 :=
            mul_le_mul_of_nonneg_right hh (sq_nonneg _)
          _ = _ := by ring
      _ = (4*((m : ℝ)+1)+1) * cm (m+1)^2 * (2*(m : ℝ)+2)^2 := by
        rw [← hs, mul_assoc]

lemma bmc (n : ℕ) :
    1 / (4*(n : ℝ)+2) ≤ bm (n*n) (n*n/2) := by
  let m := n*n/2
  have hN : 2*m ≤ n*n := by dsimp [m]; omega
  have hN' : n*n ≤ 2*m+1 := by dsimp [m]; omega
  have hM : (4*(m : ℝ)+1) ≤ (2*(n : ℝ)+1)^2 := by
    have hh : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ)*(n : ℝ) := by exact_mod_cast hN
    nlinarith
  have hp : 0 ≤ cm m := by unfold cm; positivity
  have hc := cms m
  have hl : 1/(2*(n : ℝ)+1) ≤ cm m := by
    apply (div_le_iff₀ (by positivity)).2
    have h₁ : 1 ≤ (cm m * (2*(n : ℝ)+1))^2 := by
      rw [mul_pow, mul_comm]
      exact hc.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
    nlinarith only [h₁, mul_nonneg hp (show 0 ≤ 2*(n : ℝ)+1 by positivity),
      sq_nonneg (cm m * (2*(n : ℝ)+1) - 1)]
  change 1 / (4*(n : ℝ)+2) ≤ bm (n*n) m
  calc
    1 / (4*(n : ℝ)+2) = (1/(2*(n : ℝ)+1))/2 := by field_simp; ring
    _ ≤ cm m / 2 := by gcongr
    _ = ((2*m).choose m : ℝ) / (2 : ℝ)^(2*m+1) := by
      rw [cm, Nat.centralBinom, pow_succ, pow_mul, div_div]
      norm_num
    _ ≤ bm (n*n) m := by
      unfold bm
      calc
        _ ≤ ((n*n).choose m : ℝ) / (2 : ℝ)^(2*m+1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose m hN) (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hN')

lemma bms {n d : ℕ} (hn : 32 ≤ n) (hd : d < 2*n) :
    bm (n*n) (n*n/2+d) ≤
      (1+16/(n : ℝ)) * bm (n*n) (n*n/2+(d+1)) := by
  let N := n*n
  let k := N/2+d
  have h8 : 8*n ≤ N := Nat.mul_le_mul_right n (by omega)
  have h1 : k+1 ≤ N-k+4*n := by dsimp [k]; omega
  have h2 : N ≤ 4*(N-k) := by dsimp [k]; omega
  have hc : (k : ℝ)+1 ≤ (1+16/(n : ℝ)) * ((N-k : ℕ) : ℝ) := by
    have h1' : (k : ℝ)+1 ≤ ((N-k : ℕ) : ℝ) + 4*(n : ℝ) := by exact_mod_cast h1
    have h2' : (n : ℝ)*(n : ℝ) ≤ 4*((N-k : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 : 4*(n : ℝ) ≤ 16/(n : ℝ) * ((N-k : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < n)).2
      linarith
    linarith
  have he : ((N.choose (k+1) : ℕ) : ℝ) * ((k : ℝ)+1) =
      (N.choose k : ℝ) * ((N-k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N k
  have hpos : 0 < ((N-k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N-k by omega)
  change bm N k ≤ (1+16/(n : ℝ)) * bm N (k+1)
  unfold bm
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (N.choose (k+1) : ℝ) * ((k : ℝ)+1) := he.symm
    _ ≤ (N.choose (k+1) : ℝ) * ((1+16/(n : ℝ)) * ((N-k : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/- Each layer within two matrix widths of the ct has ms bounded below by a constant
   times the reciprocal of the matrix width. -/
lemma bmn {n d : ℕ} (hn : 32 ≤ n) (hd : d ≤ 2*n) :
    1 / (6 * (n : ℝ) * exp 32) ≤ bm (n*n) (n*n/2+d) := by
  let c := 1+16/(n : ℝ)
  have hnn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcp : 0 ≤ c := by dsimp [c]; positivity
  have hi (j : ℕ) (hj : j ≤ 2*n) :
      bm (n*n) (n*n/2) ≤ c^j * bm (n*n) (n*n/2+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ c^j * bm (n*n) (n*n/2+j) := ih (by omega)
        _ ≤ c^j * (c * bm (n*n) (n*n/2+(j+1))) :=
          mul_le_mul_of_nonneg_left (bms hn (by omega)) (pow_nonneg hcp _)
        _ = _ := by rw [pow_succ, mul_assoc]
  have hc : c^d ≤ exp 32 := by
    have hb : c ≤ exp (16/(n : ℝ)) := by
      simpa [c, add_comm] using add_one_le_exp (16/(n : ℝ))
    calc
      c^d ≤ exp (16/(n : ℝ))^d := pow_le_pow_left₀ hcp hb _
      _ = exp ((d : ℝ) * (16/(n : ℝ))) := by rw [exp_nat_mul]
      _ ≤ exp 32 := by
        apply exp_le_exp.mpr
        rw [mul_comm, div_mul_eq_mul_div]
        apply (div_le_iff₀ hnn).2
        have h' : (d : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hd
        linarith
  have hp : 0 ≤ bm (n*n) (n*n/2+d) := by unfold bm; positivity
  have hm := (bmc n).trans ((hi d hd).trans (mul_le_mul_of_nonneg_right hc hp))
  have he : 0 < exp 32 := exp_pos _
  apply (div_le_iff₀ (by positivity : 0 < 6*(n : ℝ)*exp 32)).2
  have h₀ := (div_le_iff₀ (by positivity : 0 < 4*(n : ℝ)+2)).1 hm
  have hh : (4*(n : ℝ)+2)*exp 32 ≤ 6*(n : ℝ)*exp 32 := by
    apply mul_le_mul_of_nonneg_right _ he.le
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  calc
    1 ≤ exp 32 * bm (n*n) (n*n/2+d) * (4*(n : ℝ)+2) := h₀
    _ = bm (n*n) (n*n/2+d) * ((4*(n : ℝ)+2)*exp 32) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hp

lemma afs {α β : Type*} [Fintype α] (s : Finset β) (f : β → α → ℝ) :
    av (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av (f i) := by
  simp only [av, ← sum_div]
  rw [sum_comm]

lemma mb {n j w : ℕ} (hn : 32 ≤ n) (hw : j+w ≤ 2*n) :
    ((w : ℝ)+1) / (6*(n : ℝ)*exp 32) ≤
      ms (fun M : Mat n => ∃ d ∈ Icc j (j+w), (ons M).card = n*n/2+d) := by
  classical
  let s := Icc j (j+w)
  let f (d : ℕ) := ind (fun M : Mat n => (ons M).card = n*n/2+d)
  have hf (M : Mat n) :
      (∑ d ∈ s, f d M) ≤ ind (fun M => ∃ d ∈ s, (ons M).card = n*n/2+d) M := by
    unfold ind
    split_ifs with he
    · obtain ⟨d, hd, hd'⟩ := he
      rw [sum_eq_single_of_mem d hd]
      · simp [f, ind, hd']
      · intro i _ hi
        have : (ons M).card ≠ n*n/2+i := by omega
        simp [f, ind, this]
    · apply sum_nonpos
      intro d hd
      have : (ons M).card ≠ n*n/2+d := fun hh => he ⟨d, hd, hh⟩
      simp [f, ind, this]
  have h := ale hf
  change av (fun M => ∑ d ∈ s, f d M) ≤ _ at h
  rw [afs] at h
  apply le_trans _ h
  have hcard : s.card = w+1 := by simp [s, Nat.card_Icc]; omega
  have hconst : (∑ _ ∈ s, 1 / (6*(n : ℝ)*exp 32)) =
      ((w : ℝ)+1) / (6*(n : ℝ)*exp 32) := by
    simp only [sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [← hconst]
  apply sum_le_sum
  intro d hd
  change _ ≤ ms (fun M : Mat n => (ons M).card = n*n/2+d)
  rw [mno]
  exact bmn hn ((mem_Icc.mp hd).2.trans hw)

lemma inv_n_bounds {n : ℕ} (hn : 2 ≤ n) : 0 < 1/(n : ℝ) ∧ 1/(n : ℝ) ≤ 1/2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by norm_num) hn'⟩

lemma qb {n : ℕ} (hn : 2 ≤ n) :
    1+1/(n : ℝ) ≤ q n ∧ q n ≤ 1+4/(n : ℝ) := by
  obtain ⟨ht, ht'⟩ := inv_n_bounds hn
  have h₀ : 0 < 1-1/(n : ℝ) := by linarith
  constructor
  · apply (le_div_iff₀ h₀).2
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  · apply (div_le_iff₀ h₀).2
    rw [show (4 : ℝ)/(n : ℝ) = 4*(1/(n : ℝ)) by ring]
    nlinarith only [mul_nonneg ht.le (show 0 ≤ 1-2*(1/(n : ℝ)) by linarith)]

lemma qpe {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    q n ^ k ≤ exp (4*(k : ℝ)/(n : ℝ)) := by
  have hq := qb hn
  have h0 : 0 ≤ q n := le_trans (by positivity) hq.1
  calc
    q n ^ k ≤ (1+4/(n : ℝ))^k := pow_le_pow_left₀ h0 hq.2 _
    _ ≤ exp (4/(n : ℝ))^k :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using add_one_le_exp (4/(n : ℝ))) _
    _ = _ := by rw [← exp_nat_mul]; congr 1; ring

lemma cg {n : ℕ} (hn : 2 ≤ n) : 1/4 ≤ ct n := by
  let c := n*n/2
  let r := n*n-c-c
  let t : ℝ := 1/(n : ℝ)
  have ht : 0 < t ∧ t ≤ 1/2 := inv_n_bounds hn
  have hc : 2*c ≤ n*n := by dsimp [c]; omega
  have hr : r ≤ 1 := by dsimp [r, c]; omega
  have hc' : 2*(c : ℝ) ≤ (n : ℝ)*(n : ℝ) := by exact_mod_cast hc
  have hct : (c : ℝ)*t^2 ≤ 1/2 := by
    dsimp [t]
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).2
    nlinarith
  have hpair : 1/2 ≤ (1-t^2)^c := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (a := -t^2) (by nlinarith [ht.1, ht.2]) c)
    linarith
  have htail : 1/2 ≤ (1-t)^r := by
    interval_cases r <;> simp <;> linarith
  have hsplit : n*n-c = c+r := by dsimp [r]; omega
  change 1/4 ≤ (1+t)^c * (1-t)^(n*n-c)
  rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, show (1+t)*(1-t) = 1-t^2 by ring]
  calc
    (1/4 : ℝ) = (1/2)*(1/2) := by norm_num
    _ ≤ _ := mul_le_mul hpair htail (by norm_num) (by linarith only [hpair])

noncomputable def sl (n : ℕ) : ℝ := (n.factorial : ℝ)/(2 : ℝ)^n

lemma sp (n : ℕ) : 0 < sl n := by
  have h : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  exact div_pos h (by positivity)

lemma sg {n : ℕ} (hn : 6 ≤ n) : 8 ≤ sl n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^(6+d))).2
  suffices h : 8 * 2^(6+d) ≤ (6+d).factorial by exact_mod_cast h
  calc
    8 * 2^(6+d) = 512 * 2^d := by rw [pow_add]; norm_num; ring
    _ ≤ (6 : ℕ).factorial * (6+1)^d := by
      apply Nat.mul_le_mul (by decide)
      exact pow_le_pow_left' (by decide) d
    _ ≤ _ := Nat.factorial_mul_pow_le_factorial

lemma ed {u x : ℝ} (hu : 0 < u) (hx : u ≤ x) :
    ∃ m : ℕ, x ≤ u*2^m ∧ u*2^m ≤ 2*x := by
  classical
  have hex : ∃ m : ℕ, x ≤ u*2^m := by
    obtain ⟨k, hk⟩ := exists_nat_ge (x/u)
    have hs : (k : ℝ) ≤ (2 : ℝ)^k := by
      have hp := one_add_mul_le_pow (R := ℝ) (a := 1) (by norm_num) k
      norm_num at hp
      linarith
    exact ⟨k, by simpa [mul_comm] using (div_le_iff₀ hu).mp (hk.trans hs)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hxp : 0 < x := hu.trans_le hx
  cases h : Nat.find hex with
  | zero => simp; linarith
  | succ k =>
    have hlt : u*(2 : ℝ)^k < x := lt_of_not_ge (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith only [hlt]

lemma sex (n : ℕ) (M : Mat n) :
    sc n M * sl n = (perm n M : ℝ) := by
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [seq, sl]
  field_simp

/- Starting at the ct, the px crosses an interior dyadic interval and stays
   inside it for a linear number of layers. -/
lemma ib {u v : ℝ} (hu : 1 < u) (huv : u < v) (hv : v < 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m j w : ℕ, j+w ≤ 2*n ∧ η*(n : ℝ) ≤ (w : ℝ)+1 ∧
        1/4 ≤ u*(2 : ℝ)^m/sl n ∧
        ∀ M : Mat n, (∃ d ∈ Icc j (j+w), (ons M).card = n*n/2+d) →
          u*(2 : ℝ)^m/sl n ≤ px n M ∧ px n M ≤ v*(2 : ℝ)^m/sl n := by
  classical
  let η := (v-u)/(8*v)
  have hv₀ : 0 < v := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have h8 : 8*η = 1-u/v := by dsimp [η]; field_simp
  have hη' : η ≤ 1 := by
    have h : 0 < u/v := by positivity
    linarith
  refine ⟨η, hη, ?_⟩
  have hn : ∀ᶠ n : ℕ in atTop, 32 ≤ n := eventually_ge_atTop _
  obtain ⟨N, hN⟩ := exists_nat_ge (1/η)
  filter_upwards [hn, eventually_ge_atTop N] with n hn hnN
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hNn : 1 ≤ η*(n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (hN.trans (by exact_mod_cast hnN))
  have hc := cg (show 2 ≤ n by omega)
  have hs := sp n
  have hscale := sg (show 6 ≤ n by omega)
  have hcen : 0 < ct n := by linarith
  have hx : u ≤ sl n * ct n := by
    have h := mul_le_mul hscale hc (by norm_num) hs.le
    linarith
  obtain ⟨m, hm₁, hm₂⟩ := ed (show 0 < u by linarith) hx
  let T := u*(2 : ℝ)^m/sl n
  have hT₁ : ct n ≤ T := (le_div_iff₀ hs).2 (by simpa [mul_comm] using hm₁)
  have hT₂ : T ≤ 2*ct n := by
    apply (div_le_iff₀ hs).2
    calc
      _ ≤ 2*(sl n*ct n) := hm₂
      _ = _ := by ring
  have hq := qb (show 2 ≤ n by omega)
  have htpos : 0 < 1/(n : ℝ) := by positivity
  have hq₁ : 1 ≤ q n := (le_add_of_nonneg_right htpos.le).trans hq.1
  have hq₀ : 0 ≤ q n := zero_le_one.trans hq₁
  have hqn : 2 ≤ q n^n := by
    have h := one_add_mul_le_pow (a := 1/(n : ℝ)) ((by norm_num : (-2 : ℝ) ≤ 0).trans htpos.le) n
    have ht : (n : ℝ) * (1/(n : ℝ)) = 1 := by field_simp
    rw [ht] at h
    exact (by norm_num : (2 : ℝ) ≤ 1+1).trans
      (h.trans (pow_le_pow_left₀ (by positivity) hq.1 _))
  have hex : ∃ j : ℕ, T ≤ ct n*q n^j :=
    ⟨n, hT₂.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hqn hcen.le)⟩
  let j := Nat.find hex
  have hj : j ≤ n := Nat.find_min' hex (hT₂.trans (by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hqn hcen.le))
  have hj₁ : T ≤ ct n*q n^j := Nat.find_spec hex
  have hj₂ : ct n*q n^j ≤ T*q n := by
    cases he : j with
    | zero =>
      simpa only [he, pow_zero, mul_one] using hT₁.trans (le_mul_of_one_le_right
        (hcen.le.trans hT₁) hq₁)
    | succ k =>
      have hlt : ct n*q n^k < T := lt_of_not_ge (Nat.find_min hex (by omega))
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlt.le hq₀
  let w := ⌊η*(n : ℝ)⌋₊
  have hw₁ : (w : ℝ) ≤ η*(n : ℝ) := Nat.floor_le (by positivity)
  have hw₂ : η*(n : ℝ) ≤ (w : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hw₃ : w ≤ n := by
    exact_mod_cast hw₁.trans (mul_le_of_le_one_left hn₀.le hη')
  have hpow : q n^(w+1) ≤ v/u := by
    have hp : 0 < u/v := by positivity
    have hsmall : 8*η < 1 := by rw [h8]; linarith
    calc
      _ ≤ exp (4*((w+1 : ℕ) : ℝ)/(n : ℝ)) :=
        qpe (show 2 ≤ n by omega) (w+1)
      _ ≤ exp (8*η) := by
        apply exp_le_exp.mpr
        apply (div_le_iff₀ hn₀).2
        push_cast
        linarith
      _ ≤ 1/(1-8*η) := exp_bound_div_one_sub_of_interval (by positivity) hsmall
      _ = v/u := by
        have hu₀ : u ≠ 0 := by linarith
        rw [h8, sub_sub_cancel]
        field_simp
  refine ⟨m, j, w, by omega, hw₂, hc.trans hT₁, ?_⟩
  intro M hM
  obtain ⟨d, hd, hdM⟩ := hM
  obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
  have hnn : 8*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hdn : n*n/2+d ≤ n*n := by omega
  rw [pc (show 2 ≤ n by omega) hdn M hdM]
  change T ≤ ct n*q n^d ∧ ct n*q n^d ≤ v*2^m/sl n
  constructor
  · exact hj₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₁ hd₁) hcen.le)
  · calc
      _ ≤ ct n*q n^(j+w) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₁ hd₂) hcen.le
      _ = (ct n*q n^j)*q n^w := by rw [pow_add, mul_assoc]
      _ ≤ (T*q n)*q n^w := mul_le_mul_of_nonneg_right hj₂ (pow_nonneg hq₀ _)
      _ = T*q n^(w+1) := by rw [pow_succ', mul_assoc]
      _ ≤ T*(v/u) := mul_le_mul_of_nonneg_left hpow (hcen.le.trans hT₁)
      _ = _ := by dsimp [T]; field_simp

lemma adc {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    av (fun x => f x / c) = av f / c := by
  simp only [av, sum_div]
  exact sum_congr rfl (fun _ _ => div_right_comm _ _ _)

lemma mcmp {α : Type*} [Fintype α] (P Q : α → Prop) (f g : α → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x, P x → |f x - g x| ≤ ε → Q x) :
    ms P ≤ ms Q + av (fun x => (f x-g x)^2) / ε^2 := by
  have hpt (x : α) : ind P x ≤ ind Q x + (f x-g x)^2/ε^2 := by
    have h0 : 0 ≤ (f x-g x)^2/ε^2 := by positivity
    by_cases hx : P x
    · by_cases hq : Q x
      · simp [ind, hx, hq, h0]
      · have hl : ε < |f x-g x| := lt_of_not_ge fun he => hq (h x hx he)
        have hs : ε^2 ≤ (f x-g x)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hε.le hl.le 2
        have h1 : 1 ≤ (f x-g x)^2/ε^2 := (le_div_iff₀ (by positivity)).2 (by simpa)
        simpa [ind, hx, hq] using h1
    · by_cases hq : Q x <;> simp [ind, hx, hq] <;> linarith
  unfold ms
  rw [← adc, ← aa]
  exact ale hpt

def hit (a b : ℝ) (n : ℕ) (M : Mat n) : Prop :=
  ∃ m ∈ range (Nat.log 2 n.factorial + 1),
    b * (2 : ℝ)^m ≤ (perm n M : ℝ) ∧
      (perm n M : ℝ) ≤ a * (2 : ℝ)^m

lemma fe (a b : ℝ) (n : ℕ) : frac a b n = ms (hit a b n) := by
  rw [mec, cmat, Nat.cast_pow, Nat.cast_ofNat]
  rfl

lemma hoc {a b u v : ℝ} (hb : 1 < b) (hbu : b < u) (hva : v < a)
    {n m : ℕ} {M : Mat n}
    (ht : 1/4 ≤ u*(2 : ℝ)^m/sl n)
    (h₁ : u*(2 : ℝ)^m/sl n ≤ px n M)
    (h₂ : px n M ≤ v*(2 : ℝ)^m/sl n)
    (hclose : |sc n M-px n M| ≤ min (u-b) (a-v)/(4*u)) :
    hit a b n M := by
  let t := (2 : ℝ)^m/sl n
  have hs := sp n
  have hu : 0 < u := by linarith
  have ht' : 1/(4*u) ≤ t := by
    apply (div_le_iff₀ (by positivity : 0 < 4*u)).2
    have hh : 1/4 ≤ u*t := by simpa [t, mul_div_assoc] using ht
    linarith only [hh, show t*(4*u) = 4*(u*t) by ring]
  have hε₁ : min (u-b) (a-v)/(4*u) ≤ (u-b)*t := by
    calc
      _ ≤ (u-b)/(4*u) := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (u-b)*(1/(4*u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by linarith)
  have hε₂ : min (u-b) (a-v)/(4*u) ≤ (a-v)*t := by
    calc
      _ ≤ (a-v)/(4*u) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (a-v)*(1/(4*u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by linarith)
  have h₁' : u*t ≤ px n M := by simpa [t, mul_div_assoc] using h₁
  have h₂' : px n M ≤ v*t := by simpa [t, mul_div_assoc] using h₂
  have hlo : b*t ≤ sc n M := by
    linarith only [h₁', hε₁, (abs_le.mp hclose).1]
  have hhi : sc n M ≤ a*t := by
    linarith only [h₂', hε₂, (abs_le.mp hclose).2]
  have ht_eq : t * sl n = (2 : ℝ)^m := div_mul_cancel₀ _ hs.ne'
  have hlo' : b * (2 : ℝ)^m ≤ (perm n M : ℝ) := by
    simpa only [mul_assoc, ht_eq, sex] using mul_le_mul_of_nonneg_right hlo hs.le
  have hhi' : (perm n M : ℝ) ≤ a * (2 : ℝ)^m := by
    simpa only [mul_assoc, ht_eq, sex] using mul_le_mul_of_nonneg_right hhi hs.le
  have hb' : (2 : ℝ)^m ≤ b * (2 : ℝ)^m := by
    simpa using mul_le_mul_of_nonneg_right hb.le (show 0 ≤ (2 : ℝ)^m by positivity)
  have hpow : 2^m ≤ perm n M := by exact_mod_cast hb'.trans hlo'
  have hm : m ≤ Nat.log 2 n.factorial :=
    Nat.le_log_of_pow_le (by decide) (hpow.trans (plf n M))
  exact ⟨m, mem_range.mpr (Nat.lt_succ_of_le hm), hlo', hhi'⟩

lemma fpb (a b : ℝ) (hb : 1 < b) (hab : b < a) (ha : a < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c/2 ≤ frac a b n := by
  let u := (2*b+a)/3
  let v := (b+2*a)/3
  have hbu : b < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u, v]; linarith
  have hva : v < a := by dsimp [v]; linarith
  obtain ⟨η, hη, hband⟩ := ib (hb.trans hbu) huv (hva.trans ha)
  let c := η/(6*exp 32)
  let ε := min (u-b) (a-v)/(4*u)
  have hu : 0 < u := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hε : 0 < ε := by
    exact div_pos (lt_min (sub_pos.mpr hbu) (sub_pos.mpr hva)) (by positivity)
  have hzero : (0 : ℝ) < c/2*ε^2 := by positivity
  have herr : ∀ᶠ n : ℕ in atTop, av (fun M => (sc n M-px n M)^2) < c/2*ε^2 :=
    error_tendsto.eventually (gt_mem_nhds hzero)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hband, herr, eventually_ge_atTop 32] with n hn herr hn32
  obtain ⟨m,j,w,hw,hw',ht,hproxy⟩ := hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let P (M : Mat n) := ∃ d ∈ Icc j (j+w), (ons M).card = n*n/2+d
  have hP : c ≤ ms P := by
    apply le_trans _ (mb hn32 hw)
    apply (le_div_iff₀ (by positivity : 0 < 6*(n : ℝ)*exp 32)).2
    have he : c*(6*(n : ℝ)*exp 32) = η*(n : ℝ) := by dsimp [c]; field_simp
    exact he.trans_le hw'
  have hcmp := mcmp P (hit a b n) (sc n) (px n) hε
    (fun M hM hclose =>
      hoc hb hbu hva ht (hproxy M hM).1 (hproxy M hM).2 hclose)
  have herror : av (fun M => (sc n M-px n M)^2)/ε^2 < c/2 :=
    (div_lt_iff₀ (by positivity)).2 herr
  rw [fe]
  linarith only [hP.trans hcmp, herror]

end Proof_S_mo_392768

theorem OMA.solution : type_of% @OMA.S_mo_392768.main := by
  intro a b hb hab hmul ha
  have ha' : a < 2 := hmul.trans ha
  obtain ⟨c, hc, h⟩ := Proof_S_mo_392768.fpb a b hb hab ha'
  refine ⟨Polynomial.C (2/c), ?_⟩
  filter_upwards [h] with n hn
  simp only [Polynomial.eval_C]
  constructor
  · positivity
  · simpa [div_div_eq_mul_div, mul_comm] using hn