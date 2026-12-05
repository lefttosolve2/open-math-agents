import OMAStatements.S_mo_364189
import Mathlib

open scoped Classical
open MvPolynomial

namespace Mo364189

section FinStrictMono

lemma strictMono_val_ge {a b : ℕ} {f : Fin a → Fin b} (hf : StrictMono f) (i : Fin a) :
    (i : ℕ) ≤ (f i : ℕ) := by
  rcases a with _ | a
  · exact Fin.elim0 i
  · induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (f i.castSucc : ℕ) < (f i.succ : ℕ) := hf Fin.castSucc_lt_succ
      simp only [Fin.val_castSucc] at ih hlt
      simp only [Fin.val_succ]
      omega

lemma strictMono_val_ge_succ {a b : ℕ} {f : Fin a → Fin b} (hf : StrictMono f)
    (h0 : ∀ i, (f i : ℕ) ≠ 0) (i : Fin a) :
    (i : ℕ) + 1 ≤ (f i : ℕ) := by
  rcases a with _ | a
  · exact Fin.elim0 i
  · induction i using Fin.induction with
    | zero =>
      have := h0 0
      simp only [Fin.val_zero]
      omega
    | succ i ih =>
      have hlt : (f i.castSucc : ℕ) < (f i.succ : ℕ) := hf Fin.castSucc_lt_succ
      simp only [Fin.val_castSucc] at ih hlt
      simp only [Fin.val_succ]
      omega

lemma strictMono_val_le_aux {a : ℕ} {f : Fin a → Fin a} (hf : StrictMono f) :
    ∀ d (i : Fin a), (i : ℕ) + d = a → (f i : ℕ) ≤ (i : ℕ)
  | 0, i, h => absurd h (by omega)
  | 1, i, h => by
    have := (f i).isLt
    omega
  | d + 2, i, h => by
    let i' : Fin a := ⟨i.val + 1, by omega⟩
    have hi'val : (i' : ℕ) = i.val + 1 := rfl
    have hi' : (f i' : ℕ) ≤ (i' : ℕ) := strictMono_val_le_aux hf (d + 1) i' (by omega)
    have hlt : (f i : ℕ) < (f i' : ℕ) := hf (by change i.val < i'.val; omega)
    omega

lemma strictMono_fin_eq_id {a : ℕ} {f : Fin a → Fin a} (hf : StrictMono f) (i : Fin a) :
    f i = i := by
  ext
  have h1 := strictMono_val_ge hf i
  have h2 := strictMono_val_le_aux hf (a - i.val) i (by omega)
  omega

lemma strictMono_fin_lt_eq {a b : ℕ} {f : Fin a → Fin b} (hf : StrictMono f)
    (hb : ∀ i, (f i : ℕ) < a) (i : Fin a) :
    (f i : ℕ) = (i : ℕ) := by
  let g : Fin a → Fin a := fun t => ⟨(f t : ℕ), hb t⟩
  have hg : StrictMono g := fun s t hst => by
    change (f s : ℕ) < (f t : ℕ)
    exact hf hst
  have := congrArg Fin.val (strictMono_fin_eq_id hg i)
  simpa [g] using this

end FinStrictMono

section ColPermAndGrid

def colPerm (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) : Fin m ≃ Fin m where
  toFun j :=
    if h1 : j.val = k - 1 then ⟨0, by omega⟩
    else if h2 : j.val < k - 1 then ⟨j.val + 1, by have := j.isLt; omega⟩
    else j
  invFun u :=
    if h1 : u.val = 0 then ⟨k - 1, by omega⟩
    else if h2 : u.val < k then ⟨u.val - 1, by have := u.isLt; omega⟩
    else u
  left_inv j := by
    have hjlt := j.isLt
    apply Fin.ext
    by_cases h1 : j.val = k - 1
    · simp [h1]
    · by_cases h2 : j.val < k - 1
      · have hb : j.val + 1 < k := by omega
        simp [h1, h2, hb]
      · have ha : j.val ≠ 0 := by omega
        have hb : ¬ j.val < k := by omega
        simp [h1, h2, ha, hb]
  right_inv u := by
    have hult := u.isLt
    apply Fin.ext
    by_cases h1 : u.val = 0
    · simp [h1]
    · by_cases h2 : u.val < k
      · have ha : u.val - 1 ≠ k - 1 := by omega
        have hb : u.val - 1 < k - 1 := by omega
        simp [h1, h2, ha, hb]; omega
      · have ha : u.val ≠ k - 1 := by omega
        have hb : ¬ u.val < k - 1 := by omega
        simp [h1, h2, ha, hb]

lemma colPerm_val_lt {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {j : Fin m} (hj : j.val < k - 1) :
    (colPerm m k hk1 hkm j : ℕ) = j.val + 1 := by
  have h1 : j.val ≠ k - 1 := by omega
  simp [colPerm, h1, hj]

lemma colPerm_val_ne_zero {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {j : Fin m} (hj : j.val + 1 ≠ k) :
    (colPerm m k hk1 hkm j : ℕ) ≠ 0 := by
  have h1 : j.val ≠ k - 1 := by omega
  by_cases h2 : j.val < k - 1
  · simp [colPerm, h1, h2]
  · simp [colPerm, h1, h2]; omega

lemma colPerm_val_lt_k {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {j : Fin m} (hj : j.val < k) :
    (colPerm m k hk1 hkm j : ℕ) < k := by
  by_cases h1 : j.val = k - 1
  · simp [colPerm, h1]; omega
  · by_cases h2 : j.val < k - 1
    · simp [colPerm, h1, h2]; omega
    · omega

def gridEquiv {n m : ℕ} (π : Fin m ≃ Fin m) : Fin n × Fin m ≃ Fin (n * m) where
  toFun p := ⟨p.1.val * m + (π p.2).val, by
    have h1 := p.1.isLt
    have h2 := (π p.2).isLt
    nlinarith⟩
  invFun q :=
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd q.isLt (by simp)
      · exact hm
    (⟨q.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by nlinarith [q.isLt])⟩,
     π.symm ⟨q.val % m, Nat.mod_lt _ hm⟩)
  left_inv p := by
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 p.2)
    have h2 := (π p.2).isLt
    ext
    · change (p.1.val * m + (π p.2).val) / m = p.1.val
      rw [Nat.mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt h2, Nat.add_zero]
    · change (π.symm ⟨(p.1.val * m + (π p.2).val) % m, _⟩).val = p.2.val
      have hmod : (⟨(p.1.val * m + (π p.2).val) % m,
          Nat.mod_lt _ hm⟩ : Fin m) = π p.2 := by
        ext
        change (p.1.val * m + (π p.2).val) % m = (π p.2).val
        rw [Nat.mul_comm p.1.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      rw [hmod, Equiv.symm_apply_apply]
  right_inv q := by
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd q.isLt (by simp)
      · exact hm
    ext
    change (q.val / m) * m + (π (π.symm ⟨q.val % m, Nat.mod_lt _ hm⟩)).val = q.val
    rw [Equiv.apply_symm_apply]
    simp only []
    exact Nat.div_add_mod' q.val m

lemma gridEquiv_lt_iff {n m : ℕ} (π : Fin m ≃ Fin m) (p q : Fin n × Fin m) :
    gridEquiv π p < gridEquiv π q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ π p.2 < π q.2) := by
  change p.1.val * m + (π p.2).val < q.1.val * m + (π q.2).val ↔
    p.1.val < q.1.val ∨ (p.1 = q.1 ∧ (π p.2).val < (π q.2).val)
  have hp := (π p.2).isLt
  have hq := (π q.2).isLt
  constructor
  · intro h
    by_cases h1 : p.1.val < q.1.val
    · exact Or.inl h1
    · by_cases h2 : p.1.val = q.1.val
      · right
        exact ⟨Fin.ext h2, by rw [h2] at h; omega⟩
      · exfalso
        have h3 : q.1.val + 1 ≤ p.1.val := by omega
        nlinarith
  · rintro (h1 | ⟨h1, h2⟩)
    · nlinarith
    · rw [h1]
      omega

end ColPermAndGrid

section MonomialLex

def monLt {n m : ℕ} (π : Fin m ≃ Fin m) (d₁ d₂ : (Fin n × Fin m) →₀ ℕ) : Prop :=
  ∃ p : Fin (n * m),
    (∀ q < p, d₁ ((gridEquiv π).symm q) = d₂ ((gridEquiv π).symm q)) ∧
    d₁ ((gridEquiv π).symm p) < d₂ ((gridEquiv π).symm p)

def monLe {n m : ℕ} (π : Fin m ≃ Fin m) (d₁ d₂ : (Fin n × Fin m) →₀ ℕ) : Prop :=
  d₁ = d₂ ∨ monLt π d₁ d₂

lemma monLt_irrefl {n m : ℕ} (π : Fin m ≃ Fin m) (d : (Fin n × Fin m) →₀ ℕ) :
    ¬ monLt π d d := by
  rintro ⟨p, _, h⟩
  omega

lemma monLt_trans {n m : ℕ} (π : Fin m ≃ Fin m) {a b c : (Fin n × Fin m) →₀ ℕ}
    (hab : monLt π a b) (hbc : monLt π b c) : monLt π a c := by
  rcases hab with ⟨p₁, h1eq, h1lt⟩
  rcases hbc with ⟨p₂, h2eq, h2lt⟩
  rcases lt_trichotomy p₁ p₂ with h | rfl | h
  · refine ⟨p₁, fun q hq => ?_, ?_⟩
    · rw [h1eq q hq, h2eq q (lt_trans hq h)]
    · rw [← h2eq p₁ h]; exact h1lt
  · refine ⟨p₁, fun q hq => by rw [h1eq q hq, h2eq q hq], lt_trans h1lt h2lt⟩
  · refine ⟨p₂, fun q hq => ?_, ?_⟩
    · rw [h1eq q (lt_trans hq h), h2eq q hq]
    · rw [h1eq p₂ h]; exact h2lt

lemma monLt_asymm {n m : ℕ} (π : Fin m ≃ Fin m) {a b : (Fin n × Fin m) →₀ ℕ}
    (hab : monLt π a b) : ¬ monLt π b a :=
  fun hba => monLt_irrefl π a (monLt_trans π hab hba)

lemma monLe_refl {n m : ℕ} (π : Fin m ≃ Fin m) (a : (Fin n × Fin m) →₀ ℕ) :
    monLe π a a := Or.inl rfl

lemma monLe_trans {n m : ℕ} (π : Fin m ≃ Fin m) {a b c : (Fin n × Fin m) →₀ ℕ}
    (hab : monLe π a b) (hbc : monLe π b c) : monLe π a c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (monLt_trans π hab hbc)

lemma monLe_antisymm {n m : ℕ} (π : Fin m ≃ Fin m) {a b : (Fin n × Fin m) →₀ ℕ}
    (hab : monLe π a b) (hba : monLe π b a) : a = b := by
  rcases hab with rfl | hab
  · rfl
  · rcases hba with rfl | hba
    · rfl
    · exact absurd hba (monLt_asymm π hab)

lemma monLt_trichotomy {n m : ℕ} (π : Fin m ≃ Fin m) (a b : (Fin n × Fin m) →₀ ℕ) :
    a = b ∨ monLt π a b ∨ monLt π b a := by
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    let S : Finset (Fin (n * m)) :=
      Finset.univ.filter fun p => a ((gridEquiv π).symm p) ≠ b ((gridEquiv π).symm p)
    have hS : S.Nonempty := by
      by_contra hne
      apply hab
      ext x
      have hx : gridEquiv π x ∉ S := fun hm => hne ⟨_, hm⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
        Equiv.symm_apply_apply] at hx
      exact hx
    let p₀ := S.min' hS
    have hp₀_mem : p₀ ∈ S := Finset.min'_mem S hS
    have hp₀_ne : a ((gridEquiv π).symm p₀) ≠ b ((gridEquiv π).symm p₀) :=
      (Finset.mem_filter.mp hp₀_mem).2
    have hprev : ∀ q < p₀, a ((gridEquiv π).symm q) = b ((gridEquiv π).symm q) := by
      intro q hq
      by_contra hne
      have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact not_le_of_gt hq (Finset.min'_le S q hqS)
    rcases lt_or_gt_of_ne hp₀_ne with hlt | hgt
    · exact Or.inl ⟨p₀, hprev, hlt⟩
    · exact Or.inr ⟨p₀, fun q hq => (hprev q hq).symm, hgt⟩

lemma monLt_add_right {n m : ℕ} (π : Fin m ≃ Fin m) {a b : (Fin n × Fin m) →₀ ℕ}
    (hab : monLt π a b) (c : (Fin n × Fin m) →₀ ℕ) : monLt π (a + c) (b + c) := by
  rcases hab with ⟨p, heq, hlt⟩
  refine ⟨p, fun q hq => ?_, ?_⟩
  · simp only [Finsupp.add_apply, heq q hq]
  · simp only [Finsupp.add_apply]; omega

lemma monLt_add_left {n m : ℕ} (π : Fin m ≃ Fin m) (c : (Fin n × Fin m) →₀ ℕ)
    {a b : (Fin n × Fin m) →₀ ℕ} (hab : monLt π a b) : monLt π (c + a) (c + b) := by
  rw [add_comm c a, add_comm c b]
  exact monLt_add_right π hab c

lemma monLe_add {n m : ℕ} (π : Fin m ≃ Fin m) {a₁ b₁ a₂ b₂ : (Fin n × Fin m) →₀ ℕ}
    (h1 : monLe π a₁ b₁) (h2 : monLe π a₂ b₂) : monLe π (a₁ + a₂) (b₁ + b₂) := by
  rcases h1 with rfl | h1
  · rcases h2 with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (monLt_add_left π _ h2)
  · rcases h2 with rfl | h2
    · exact Or.inr (monLt_add_right π h1 _)
    · exact Or.inr (monLt_trans π (monLt_add_right π h1 _) (monLt_add_left π _ h2))

lemma monLe_add_eq_iff {n m : ℕ} (π : Fin m ≃ Fin m) {a₁ b₁ a₂ b₂ : (Fin n × Fin m) →₀ ℕ}
    (h1 : monLe π a₁ b₁) (h2 : monLe π a₂ b₂) (heq : a₁ + a₂ = b₁ + b₂) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  constructor
  · rcases h1 with rfl | h1
    · rfl
    · exfalso
      have hlt : monLt π (a₁ + a₂) (b₁ + b₂) := by
        rcases h2 with rfl | h2
        · exact monLt_add_right π h1 _
        · exact monLt_trans π (monLt_add_right π h1 _) (monLt_add_left π _ h2)
      rw [heq] at hlt
      exact monLt_irrefl π _ hlt
  · rcases h2 with rfl | h2
    · rfl
    · exfalso
      have hlt : monLt π (a₁ + a₂) (b₁ + b₂) := by
        rcases h1 with rfl | h1
        · exact monLt_add_left π _ h2
        · exact monLt_trans π (monLt_add_right π h1 _) (monLt_add_left π _ h2)
      rw [heq] at hlt
      exact monLt_irrefl π _ hlt

lemma monLe_sum {n m : ℕ} {ι : Type*} (π : Fin m ≃ Fin m) (s : Finset ι)
    (f g : ι → (Fin n × Fin m) →₀ ℕ) (h : ∀ i ∈ s, monLe π (f i) (g i)) :
    monLe π (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => simp [monLe_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact monLe_add π (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma monLe_sum_eq {n m : ℕ} {ι : Type*} (π : Fin m ≃ Fin m) (s : Finset ι)
    (f g : ι → (Fin n × Fin m) →₀ ℕ) (h : ∀ i ∈ s, monLe π (f i) (g i))
    (heq : ∑ i ∈ s, f i = ∑ i ∈ s, g i) : ∀ i ∈ s, f i = g i := by
  induction s using Finset.induction with
  | empty => intro i hi; exact absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha] at heq
    have hrest := monLe_sum π s f g (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have ⟨hfa, hfs⟩ := monLe_add_eq_iff π (h a (Finset.mem_insert_self _ _)) hrest heq
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hfa
    · exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) hfs i hi

def finLex (N : ℕ) (f g : Fin N → ℕ) : Prop :=
  ∃ p : Fin N, (∀ q < p, f q = g q) ∧ f p < g p

lemma finLex_wf : ∀ N : ℕ, WellFounded (finLex N)
  | 0 => ⟨fun f => Acc.intro f fun _ ⟨p, _⟩ => Fin.elim0 p⟩
  | N + 1 => by
    have hacc : ∀ (a : ℕ) (g : Fin N → ℕ) (f : Fin (N + 1) → ℕ),
        f 0 = a → (fun i => f i.succ) = g → Acc (finLex (N + 1)) f := by
      intro a
      induction a using Nat.strong_induction_on with
      | h a iha =>
        intro g
        induction g using (finLex_wf N).induction with
        | h g ihg =>
          intro f hf0 hfg
          refine Acc.intro f fun f' ⟨p, heq, hlt⟩ => ?_
          revert heq hlt
          refine Fin.cases ?_ ?_ p
          · intro _ h0
            rw [hf0] at h0
            exact iha (f' 0) h0 (fun i => f' i.succ) f' rfl rfl
          · intro q hq hqlt
            have h0 : f' 0 = a := (hq 0 (Fin.succ_pos q)).trans hf0
            have hlt' : finLex N (fun i => f' i.succ) g := by
              rw [← hfg]
              exact ⟨q, fun r hr => hq r.succ (Fin.succ_lt_succ_iff.mpr hr), hqlt⟩
            exact ihg (fun i => f' i.succ) hlt' f' h0 rfl
    exact ⟨fun f => hacc (f 0) (fun i => f i.succ) f rfl rfl⟩

lemma monLt_wf {n m : ℕ} (π : Fin m ≃ Fin m) : WellFounded (monLt (n := n) π) := by
  have h : Subrelation (monLt (n := n) π)
      (InvImage (finLex (n * m)) (fun d q => d ((gridEquiv π).symm q))) :=
    fun hlt => hlt
  exact Subrelation.wf h (InvImage.wf _ (finLex_wf (n * m)))

lemma exists_max_finset {n m : ℕ} (π : Fin m ≃ Fin m)
    (s : Finset ((Fin n × Fin m) →₀ ℕ)) (hs : s.Nonempty) :
    ∃ μ ∈ s, ∀ ν ∈ s, monLe π ν μ := by
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, Finset.mem_singleton_self a, fun ν hν => by
        rw [Finset.mem_singleton.mp hν]; exact monLe_refl π a⟩
    · rcases ih hne with ⟨μ, hμs, hμmax⟩
      rcases monLt_trichotomy π a μ with heq | hlt | hgt
      · exact ⟨μ, Finset.mem_insert_of_mem hμs, fun ν hν => by
          rcases Finset.mem_insert.mp hν with rfl | hν
          · rw [heq]; exact monLe_refl π μ
          · exact hμmax ν hν⟩
      · exact ⟨μ, Finset.mem_insert_of_mem hμs, fun ν hν => by
          rcases Finset.mem_insert.mp hν with rfl | hν
          · exact Or.inr hlt
          · exact hμmax ν hν⟩
      · exact ⟨a, Finset.mem_insert_self _ _, fun ν hν => by
          rcases Finset.mem_insert.mp hν with rfl | hν
          · exact monLe_refl π _
          · exact monLe_trans π (hμmax ν hν) (Or.inr hgt)⟩

end MonomialLex

section MinorLeading

lemma prod_X_eq_monomial {ι : Type*} {K : Type*} [CommSemiring K] {α : Type*}
    (s : Finset α) (f : α → ι) :
    ∏ x ∈ s, (MvPolynomial.X (f x) : MvPolynomial ι K) =
      MvPolynomial.monomial (∑ x ∈ s, Finsupp.single (f x) 1) 1 := by
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.X,
      MvPolynomial.monomial_mul, mul_one]

noncomputable def dPerm {n m r : ℕ} (a : Fin r → Fin n) (b : Fin r → Fin m) (σ : Equiv.Perm (Fin r)) :
    (Fin n × Fin m) →₀ ℕ :=
  ∑ s : Fin r, Finsupp.single (a s, b (σ s)) 1

lemma dPerm_apply {n m r : ℕ} {a : Fin r → Fin n} {b : Fin r → Fin m}
    (ha : Function.Injective a) (σ : Equiv.Perm (Fin r)) (i : Fin n) (j : Fin m) :
    dPerm a b σ (i, j) = if ∃ s : Fin r, a s = i ∧ b (σ s) = j then 1 else 0 := by
  unfold dPerm
  rw [Finsupp.finsetSum_apply]
  split_ifs with h
  · rcases h with ⟨s, rfl, rfl⟩
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      rw [Finsupp.single_eq_of_ne]
      intro heq
      exact hts (ha (Prod.mk.inj heq).1.symm)
    · intro hm; exact absurd (Finset.mem_univ s) hm
  · apply Finset.sum_eq_zero
    intro t _
    rw [Finsupp.single_eq_of_ne]
    intro heq
    exact h ⟨t, (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩

lemma dPerm_lt_one {n m r : ℕ} (π : Fin m ≃ Fin m)
    {a : Fin r → Fin n} {b : Fin r → Fin m}
    (ha : StrictMono a) (hb : StrictMono (π ∘ b))
    (σ : Equiv.Perm (Fin r)) (hσ : σ ≠ 1) :
    monLt π (dPerm a b σ) (dPerm a b 1) := by
  have hb_inj : Function.Injective b := fun s t h =>
    hb.injective (congrArg π h)
  let S : Finset (Fin r) := Finset.univ.filter fun s => σ s ≠ s
  have hS : S.Nonempty := by
    by_contra hne
    apply hσ
    ext s
    have hs : s ∉ S := fun hm => hne ⟨s, hm⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
    exact congrArg Fin.val hs
  let s₀ := S.min' hS
  have hs₀_ne : σ s₀ ≠ s₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hprev : ∀ s < s₀, σ s = s := by
    intro s hs
    by_contra hne
    exact not_le_of_gt hs (Finset.min'_le S s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  have hs₀_lt : s₀ < σ s₀ := by
    rcases lt_or_gt_of_ne hs₀_ne with hlt | hgt
    · exfalso
      have := hprev (σ s₀) hlt
      exact hs₀_ne (σ.injective this)
    · exact hgt
  refine ⟨gridEquiv π (a s₀, b s₀), ?_, ?_⟩
  · intro q hq
    set x := (gridEquiv π).symm q with hx_def
    have hlt' : gridEquiv π x < gridEquiv π (a s₀, b s₀) := by
      simpa [hx_def] using hq
    rw [gridEquiv_lt_iff] at hlt'
    rw [dPerm_apply ha.injective, dPerm_apply ha.injective]
    rcases hlt' with hi | ⟨hi, hj⟩
    · congr 1
      apply propext
      constructor
      · rintro ⟨s, hs1, hs2⟩
        have hss₀ : s < s₀ := ha.lt_iff_lt.mp (hs1.symm ▸ hi)
        exact ⟨s, hs1, by simpa [hprev s hss₀] using hs2⟩
      · rintro ⟨s, hs1, hs2⟩
        have hss₀ : s < s₀ := ha.lt_iff_lt.mp (hs1.symm ▸ hi)
        exact ⟨s, hs1, by simpa [hprev s hss₀] using hs2⟩
    · have hL : ¬ ∃ s, a s = x.1 ∧ b (σ s) = x.2 := by
        rintro ⟨s, hs1, hs2⟩
        have hss₀ : s = s₀ := ha.injective (hs1.trans hi)
        subst hss₀
        have : π (b s₀) < π (b (σ s₀)) := hb hs₀_lt
        rw [hs2] at this
        exact not_lt_of_gt hj this
      have hR : ¬ ∃ s, a s = x.1 ∧ b ((1 : Equiv.Perm (Fin r)) s) = x.2 := by
        rintro ⟨s, hs1, hs2⟩
        have hss₀ : s = s₀ := ha.injective (hs1.trans hi)
        subst hss₀
        simp only [Equiv.Perm.one_apply] at hs2
        rw [hs2] at hj
        exact lt_irrefl _ hj
      simp only [← hx_def, Equiv.Perm.one_apply] at hR ⊢
      simp [hL, hR]
  · rw [Equiv.symm_apply_apply, dPerm_apply ha.injective, dPerm_apply ha.injective]
    have hL : ¬ ∃ s, a s = a s₀ ∧ b (σ s) = b s₀ := by
      rintro ⟨s, hs1, hs2⟩
      have hss₀ : s = s₀ := ha.injective hs1
      subst hss₀
      exact hs₀_ne (hb_inj hs2)
    have hR : ∃ s, a s = a s₀ ∧ b ((1 : Equiv.Perm (Fin r)) s) = b s₀ :=
      ⟨s₀, rfl, rfl⟩
    simp only [Equiv.Perm.one_apply] at hR ⊢
    simp [hL, hR]

lemma minor_det_eq_sum (K : Type) [CommRing K] {n m r : ℕ}
    (a : Fin r → Fin n) (b : Fin r → Fin m) :
    Matrix.det (Matrix.of fun s t : Fin r => (MvPolynomial.X (a s, b t) : MvPolynomial (Fin n × Fin m) K)) =
      ∑ σ : Equiv.Perm (Fin r),
        MvPolynomial.monomial (dPerm a b σ⁻¹) ((Equiv.Perm.sign σ : ℤ) • (1 : K)) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∏ t : Fin r, (MvPolynomial.X (a (σ t), b t) : MvPolynomial (Fin n × Fin m) K) =
      ∏ s : Fin r, (MvPolynomial.X (a s, b (σ⁻¹ s)) : MvPolynomial (Fin n × Fin m) K) := by
    refine Fintype.prod_equiv σ _ _ fun t => ?_
    simp
  simp only [Matrix.of_apply]
  rw [hprod, prod_X_eq_monomial]
  exact (map_zsmul (MvPolynomial.monomial (dPerm a b σ⁻¹)) (Equiv.Perm.sign σ : ℤ) (1 : K)).symm

lemma minor_det_coeff_diag (K : Type) [CommRing K] {n m r : ℕ} (π : Fin m ≃ Fin m)
    {a : Fin r → Fin n} {b : Fin r → Fin m}
    (ha : StrictMono a) (hb : StrictMono (π ∘ b)) :
    MvPolynomial.coeff (dPerm a b 1)
      (Matrix.det (Matrix.of fun s t : Fin r => (MvPolynomial.X (a s, b t) : MvPolynomial (Fin n × Fin m) K))) = 1 := by
  rw [minor_det_eq_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp [MvPolynomial.coeff_monomial]
  · intro σ _ hσ
    have hσ' : σ⁻¹ ≠ 1 := by
      intro h
      exact hσ (inv_eq_one.mp h)
    have hne : dPerm a b σ⁻¹ ≠ dPerm a b 1 := by
      intro heq
      have hlt := dPerm_lt_one π ha hb σ⁻¹ hσ'
      rw [heq] at hlt
      exact monLt_irrefl π _ hlt
    rw [MvPolynomial.coeff_monomial, if_neg hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma minor_det_support_le (K : Type) [CommRing K] {n m r : ℕ} (π : Fin m ≃ Fin m)
    {a : Fin r → Fin n} {b : Fin r → Fin m}
    (ha : StrictMono a) (hb : StrictMono (π ∘ b))
    {ν : (Fin n × Fin m) →₀ ℕ}
    (hν : ν ∈ (Matrix.det (Matrix.of fun s t : Fin r =>
      (MvPolynomial.X (a s, b t) : MvPolynomial (Fin n × Fin m) K))).support) :
    monLe π ν (dPerm a b 1) := by
  rw [MvPolynomial.mem_support_iff, minor_det_eq_sum, MvPolynomial.coeff_sum] at hν
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  rw [MvPolynomial.coeff_monomial] at hσ
  split_ifs at hσ with heq
  · rw [← heq]
    by_cases h1 : σ⁻¹ = 1
    · rw [h1]; exact monLe_refl π _
    · exact Or.inr (dPerm_lt_one π ha hb σ⁻¹ h1)
  · simp at hσ

end MinorLeading

section AntichainTransport

lemma antichain_transport {n m : ℕ} (π : Fin m ≃ Fin m)
    (C E : (Fin n × Fin m) →₀ ℕ)
    (hanti : ∀ p q : Fin n × Fin m, 0 < C p → 0 < C q → ¬ (p.1 < q.1 ∧ π p.2 < π q.2))
    (hrow : ∀ i : Fin n, ∑ j : Fin m, E (i, j) = ∑ j : Fin m, C (i, j))
    (hcol : ∀ j : Fin m, ∑ i : Fin n, E (i, j) = ∑ i : Fin n, C (i, j)) :
    monLe π C E := by
  by_cases hCE : C = E
  · exact Or.inl hCE
  · right
    let S : Finset (Fin (n * m)) :=
      Finset.univ.filter fun p => C ((gridEquiv π).symm p) ≠ E ((gridEquiv π).symm p)
    have hS : S.Nonempty := by
      by_contra hne
      apply hCE
      ext x
      have hx : gridEquiv π x ∉ S := fun hm => hne ⟨_, hm⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
        Equiv.symm_apply_apply] at hx
      exact hx
    let p₀ := S.min' hS
    have hp₀_ne : C ((gridEquiv π).symm p₀) ≠ E ((gridEquiv π).symm p₀) :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hprev : ∀ q < p₀, C ((gridEquiv π).symm q) = E ((gridEquiv π).symm q) := by
      intro q hq
      by_contra hne
      exact not_le_of_gt hq (Finset.min'_le S q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    refine ⟨p₀, hprev, ?_⟩
    by_contra hnotlt
    set i₀ := ((gridEquiv π).symm p₀).1
    set j₀ := ((gridEquiv π).symm p₀).2
    have hp₀_eq : (gridEquiv π).symm p₀ = (i₀, j₀) := rfl
    rw [hp₀_eq] at hp₀_ne hnotlt
    have hEltC : E (i₀, j₀) < C (i₀, j₀) := by omega
    have hCpos : 0 < C (i₀, j₀) := by omega
    let F : Fin n × Fin m → ℤ := fun p => (E p : ℤ) - (C p : ℤ)
    have hFrow : ∀ i : Fin n, ∑ j : Fin m, F (i, j) = 0 := fun i => by
      simp only [F, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (by exact_mod_cast hrow i)
    have hFcol : ∀ j : Fin m, ∑ i : Fin n, F (i, j) = 0 := fun j => by
      simp only [F, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (by exact_mod_cast hcol j)
    let α : Fin n → ℤ := fun i => if i ≤ i₀ then 1 else 0
    let β : Fin m → ℤ := fun j => if π j ≤ π j₀ then 1 else 0
    have hquad : ∑ i : Fin n, ∑ j : Fin m, (1 - α i) * (1 - β j) * F (i, j) =
        ∑ i : Fin n, ∑ j : Fin m, α i * β j * F (i, j) := by
      have h1 : ∀ i j, (1 - α i) * (1 - β j) * F (i, j) =
          F (i, j) - α i * F (i, j) - β j * F (i, j) + α i * β j * F (i, j) := fun i j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ i : Fin n, ∑ j : Fin m, F (i, j) = 0 :=
        Finset.sum_eq_zero fun i _ => hFrow i
      have s2 : ∑ i : Fin n, ∑ j : Fin m, α i * F (i, j) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hFrow i, mul_zero]
      have s3 : ∑ i : Fin n, ∑ j : Fin m, β j * F (i, j) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, hFcol j, mul_zero]
      rw [s1, s2, s3]
      ring
    have hRHS : ∑ i : Fin n, ∑ j : Fin m, α i * β j * F (i, j) = F (i₀, j₀) := by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp [α, β]
        · intro j _ hjj₀
          by_cases hle : π j ≤ π j₀
          · have hlt : π j < π j₀ := lt_of_le_of_ne hle (fun h => hjj₀ (π.injective h))
            have hq : gridEquiv π (i₀, j) < p₀ := by
              have : gridEquiv π (i₀, j) < gridEquiv π (i₀, j₀) :=
                (gridEquiv_lt_iff π _ _).mpr (Or.inr ⟨rfl, hlt⟩)
              simpa [← hp₀_eq] using this
            have heq := hprev _ hq
            rw [Equiv.symm_apply_apply] at heq
            simp [F, heq]
          · simp [β, hle]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      · intro i _ hii₀
        apply Finset.sum_eq_zero
        intro j _
        by_cases hle : i ≤ i₀
        · have hlt : i < i₀ := lt_of_le_of_ne hle hii₀
          have hq : gridEquiv π (i, j) < p₀ := by
            have : gridEquiv π (i, j) < gridEquiv π (i₀, j₀) :=
              (gridEquiv_lt_iff π _ _).mpr (Or.inl hlt)
            simpa [← hp₀_eq] using this
          have heq := hprev _ hq
          rw [Equiv.symm_apply_apply] at heq
          simp [F, heq]
        · simp [α, hle]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    have hLHS : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, (1 - α i) * (1 - β j) * F (i, j) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      by_cases hi : i ≤ i₀
      · simp [α, hi]
      · by_cases hj : π j ≤ π j₀
        · simp [β, hj]
        · have hC0 : C (i, j) = 0 := by
            by_contra hne
            exact hanti (i₀, j₀) (i, j) hCpos (Nat.pos_of_ne_zero hne)
              ⟨lt_of_not_ge hi, lt_of_not_ge hj⟩
          simp only [α, β, hi, hj, ↓reduceIte, sub_zero, one_mul, F, hC0, Nat.cast_zero, sub_zero]
          exact Nat.cast_nonneg _
    rw [hquad, hRHS] at hLHS
    have hFneg : F (i₀, j₀) < 0 := by
      simp only [F]
      omega
    omega

end AntichainTransport

section ChainLength

noncomputable def chainLen {n m : ℕ} (π : Fin m ≃ Fin m) (P : Fin n × Fin m → Prop) : ℕ → Fin m → ℕ
  | 0, _ => 0
  | i + 1, j =>
    (Finset.univ.filter fun p : Fin (i + 1) × Fin m =>
      ∃ hi : p.1.val < n, P (⟨p.1.val, hi⟩, p.2) ∧ π p.2 < π j).sup
      (fun p => chainLen π P p.1.val p.2 + 1)

lemma chainLen_succ {n m : ℕ} (π : Fin m ≃ Fin m) (P : Fin n × Fin m → Prop) (k : ℕ) (j : Fin m) :
    chainLen π P (k + 1) j =
      (Finset.univ.filter fun p : Fin (k + 1) × Fin m =>
        ∃ hi : p.1.val < n, P (⟨p.1.val, hi⟩, p.2) ∧ π p.2 < π j).sup
        (fun p => chainLen π P p.1.val p.2 + 1) := by
  rw [chainLen]

lemma chainLen_lt_of_edge {n m : ℕ} (π : Fin m ≃ Fin m) (P : Fin n × Fin m → Prop)
    {x y : Fin n × Fin m} (hx : P x) (hi : x.1 < y.1) (hj : π x.2 < π y.2) :
    chainLen π P x.1.val x.2 < chainLen π P y.1.val y.2 := by
  have hypos : 0 < y.1.val := by
    have : x.1.val < y.1.val := hi
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hypos)
  rw [hk, chainLen_succ]
  let p : Fin (k + 1) × Fin m := (⟨x.1.val, by have : x.1.val < y.1.val := hi; omega⟩, x.2)
  have hp : p ∈ Finset.univ.filter fun p : Fin (k + 1) × Fin m =>
      ∃ hi' : p.1.val < n, P (⟨p.1.val, hi'⟩, p.2) ∧ π p.2 < π y.2 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
    exact ⟨x.1.isLt, hx, hj⟩
  exact Finset.le_sup (f := fun p : Fin (k + 1) × Fin m => chainLen π P p.1.val p.2 + 1) hp

lemma exists_chain_of_chainLen {n m : ℕ} (π : Fin m ≃ Fin m) (P : Fin n × Fin m → Prop) :
    ∀ (i : ℕ) (hi : i < n) (j : Fin m), P (⟨i, hi⟩, j) →
      ∃ (a : Fin (chainLen π P i j + 1) → Fin n)
        (b : Fin (chainLen π P i j + 1) → Fin m),
        StrictMono a ∧ StrictMono (π ∘ b) ∧
        (∀ t, P (a t, b t)) ∧
        a (Fin.last _) = ⟨i, hi⟩ ∧ b (Fin.last _) = j := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi j hP
    by_cases h0 : chainLen π P i j = 0
    · refine ⟨fun _ => ⟨i, hi⟩, fun _ => j, ?_, ?_, fun _ => hP, rfl, rfl⟩
      · intro s t hst
        exfalso
        have hs := s.isLt
        have ht := t.isLt
        change s.val < t.val at hst
        omega
      · intro s t hst
        exfalso
        have hs := s.isLt
        have ht := t.isLt
        change s.val < t.val at hst
        omega
    · have hipos : 0 < i := by
        rcases i with _ | i
        · simp [chainLen] at h0
        · omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
      let S := Finset.univ.filter fun p : Fin (k + 1) × Fin m =>
        ∃ hi' : p.1.val < n, P (⟨p.1.val, hi'⟩, p.2) ∧ π p.2 < π j
      have hS : S.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply h0
        rw [chainLen_succ]
        change S.sup (fun p => chainLen π P p.1.val p.2 + 1) = 0
        rw [hne, Finset.sup_empty]
        rfl
      obtain ⟨p, hpS, hpmax⟩ := Finset.exists_mem_eq_sup S hS
        (fun p => chainLen π P p.1.val p.2 + 1)
      have hval : chainLen π P (k + 1) j = chainLen π P p.1.val p.2 + 1 := by
        rw [chainLen_succ]
        exact hpmax
      obtain ⟨hp_lt, hp_P, hp_j⟩ := (Finset.mem_filter.mp hpS).2
      obtain ⟨a', b', ha', hb', hP', ha'last, hb'last⟩ := ih p.1.val p.1.isLt hp_lt p.2 hp_P
      let L := chainLen π P p.1.val p.2
      let a1 : Fin (L + 2) → Fin n := Fin.snoc a' ⟨k + 1, hi⟩
      let b1 : Fin (L + 2) → Fin m := Fin.snoc b' j
      have ha1 : StrictMono a1 := by
        intro s t hst
        refine Fin.lastCases ?_ (fun s' => ?_) s hst
        · intro hst
          exact absurd hst (not_lt_of_ge (Fin.le_last t))
        · refine Fin.lastCases ?_ (fun t' => ?_) t
          · intro _
            simp only [a1, Fin.snoc_castSucc, Fin.snoc_last]
            have hle : a' s' ≤ a' (Fin.last L) := ha'.monotone (Fin.le_last s')
            rw [ha'last] at hle
            exact lt_of_le_of_lt hle p.1.isLt
          · intro hst
            simp only [a1, Fin.snoc_castSucc]
            exact ha' (Fin.castSucc_lt_castSucc_iff.mp hst)
      have hb1 : StrictMono (π ∘ b1) := by
        intro s t hst
        refine Fin.lastCases ?_ (fun s' => ?_) s hst
        · intro hst
          exact absurd hst (not_lt_of_ge (Fin.le_last t))
        · refine Fin.lastCases ?_ (fun t' => ?_) t
          · intro _
            simp only [Function.comp_apply, b1, Fin.snoc_castSucc, Fin.snoc_last]
            have hle : π (b' s') ≤ π (b' (Fin.last L)) := hb'.monotone (Fin.le_last s')
            rw [hb'last] at hle
            exact lt_of_le_of_lt hle hp_j
          · intro hst
            simp only [Function.comp_apply, b1, Fin.snoc_castSucc]
            exact hb' (Fin.castSucc_lt_castSucc_iff.mp hst)
      have hP1 : ∀ t, P (a1 t, b1 t) := fun t => by
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp [a1, b1, hP]
        · simp [a1, b1, hP']
      let e : Fin (chainLen π P (k + 1) j + 1) ≃o Fin (L + 2) :=
        Fin.castOrderIso (by omega)
      refine ⟨a1 ∘ e, b1 ∘ e, ha1.comp e.strictMono, hb1.comp e.strictMono,
        fun t => hP1 (e t), ?_, ?_⟩
      · have he : e (Fin.last _) = Fin.last (L + 1) := by
          ext; simp [e, L]
        simp [Function.comp_apply, he, a1]
      · have he : e (Fin.last _) = Fin.last (L + 1) := by
          ext; simp [e, L]
        simp [Function.comp_apply, he, b1]

lemma chainLen_lt_of_no_chain {n m q : ℕ} (π : Fin m ≃ Fin m) (P : Fin n × Fin m → Prop)
    (hno : ¬ ∃ (a : Fin (q + 1) → Fin n) (b : Fin (q + 1) → Fin m),
      StrictMono a ∧ StrictMono (π ∘ b) ∧ ∀ t, P (a t, b t))
    {x : Fin n × Fin m} (hx : P x) :
    chainLen π P x.1.val x.2 < q := by
  by_contra hge
  push Not at hge
  obtain ⟨a, b, ha, hb, hP, _, _⟩ := exists_chain_of_chainLen π P x.1.val x.1.isLt x.2 hx
  let f : Fin (q + 1) → Fin (chainLen π P x.1.val x.2 + 1) :=
    Fin.castLE (by omega)
  have hf : StrictMono f := fun s t hst => hst
  exact hno ⟨a ∘ f, b ∘ f, ha.comp hf, hb.comp hf, fun t => hP (f t)⟩

end ChainLength

section RankHomAndChainTheorem

abbrev Var (n m q : ℕ) := (Fin n × Fin m) ⊕ (Fin n × Fin q) ⊕ (Fin q × Fin m)

noncomputable def rankHom (K : Type) [CommRing K] {n m : ℕ}
    (Cols : Fin m → Prop) (q : ℕ) :
    MvPolynomial (Fin n × Fin m) K →ₐ[K] MvPolynomial (Var n m q) K :=
  MvPolynomial.aeval fun p : Fin n × Fin m =>
    if Cols p.2 then
      ∑ t : Fin q,
        MvPolynomial.X (Sum.inr (Sum.inl (p.1, t))) *
        MvPolynomial.X (Sum.inr (Sum.inr (t, p.2)))
    else
      MvPolynomial.X (Sum.inl p)

lemma rankHom_det_eq_zero (K : Type) [CommRing K] {n m q : ℕ}
    (Cols : Fin m → Prop)
    (a : Fin (q + 1) → Fin n) (b : Fin (q + 1) → Fin m)
    (hb : ∀ t, Cols (b t)) :
    rankHom K Cols q
      (Matrix.det (Matrix.of fun s t : Fin (q + 1) =>
        (MvPolynomial.X (a s, b t) : MvPolynomial (Fin n × Fin m) K))) = 0 := by
  rw [AlgHom.map_det]
  let A : Matrix (Fin (q + 1)) (Fin (q + 1)) (MvPolynomial (Var n m q) K) :=
    Matrix.of fun s u =>
      Fin.lastCases 0 (fun w : Fin q => MvPolynomial.X (Sum.inr (Sum.inl (a s, w)))) u
  let B : Matrix (Fin (q + 1)) (Fin (q + 1)) (MvPolynomial (Var n m q) K) :=
    Matrix.of fun u t =>
      Fin.lastCases 0 (fun w : Fin q => MvPolynomial.X (Sum.inr (Sum.inr (w, b t)))) u
  have hAB : (Matrix.of fun s t : Fin (q + 1) =>
      (MvPolynomial.X (a s, b t) : MvPolynomial (Fin n × Fin m) K)).map
      (rankHom K Cols q) = A * B := by
    ext s t
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, rankHom, aeval_X, hb t,
      ↓reduceIte, A, B]
    rw [Fin.sum_univ_castSucc]
    simp
  rw [AlgHom.mapMatrix_apply, hAB, Matrix.det_mul]
  have hA : A.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last q) (fun s => by simp [A])
  rw [hA, zero_mul]

noncomputable def entryCount {n m q : ℕ} (Cols : Fin m → Prop) (ν : (Fin n × Fin m) →₀ ℕ)
    (G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q)
    (t : Fin q) : (Fin n × Fin m) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p =>
    if hp : Cols p.2 then (Finset.univ.filter fun u : Fin (ν p) => G ⟨p, hp⟩ u = t).card else 0

lemma entryCount_apply {n m q : ℕ} (Cols : Fin m → Prop) (ν : (Fin n × Fin m) →₀ ℕ)
    (G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q)
    (t : Fin q) (p : Fin n × Fin m) :
    entryCount Cols ν G t p =
      if hp : Cols p.2 then (Finset.univ.filter fun u : Fin (ν p) => G ⟨p, hp⟩ u = t).card else 0 :=
  rfl

lemma sum_entryCount {n m q : ℕ} (Cols : Fin m → Prop) (ν : (Fin n × Fin m) →₀ ℕ)
    (G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q)
    (p : Fin n × Fin m) :
    (∑ t : Fin q, entryCount Cols ν G t) p = if Cols p.2 then ν p else 0 := by
  rw [Finsupp.finsetSum_apply]
  split_ifs with hp
  · simp only [entryCount_apply, hp, ↓reduceDIte]
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := G ⟨p, hp⟩) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa using hcard.symm
  · apply Finset.sum_eq_zero
    intro t _
    simp [entryCount_apply, hp]

noncomputable def monOf {n m q : ℕ} (Cols : Fin m → Prop) (ν : (Fin n × Fin m) →₀ ℕ)
    (G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q) :
    Var n m q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v =>
    match v with
    | Sum.inl p => if Cols p.2 then 0 else ν p
    | Sum.inr (Sum.inl (i, t)) => ∑ j : Fin m, entryCount Cols ν G t (i, j)
    | Sum.inr (Sum.inr (t, j)) => ∑ i : Fin n, entryCount Cols ν G t (i, j)

lemma monOf_eq_sum {n m q : ℕ} (Cols : Fin m → Prop) (ν : (Fin n × Fin m) →₀ ℕ)
    (G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q) :
    monOf Cols ν G =
      (∑ p : {p : Fin n × Fin m // ¬ Cols p.2},
        Finsupp.single (Sum.inl p.1 : Var n m q) (ν p.1)) +
      (∑ p : {p : Fin n × Fin m // Cols p.2}, ∑ u : Fin (ν p.1),
        (Finsupp.single (Sum.inr (Sum.inl (p.1.1, G p u)) : Var n m q) 1 +
         Finsupp.single (Sum.inr (Sum.inr (G p u, p.1.2)) : Var n m q) 1)) := by
  ext v
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
  rcases v with p | ⟨i, t⟩ | ⟨t, j⟩
  · change (if Cols p.2 then 0 else ν p) = _
    have h2 : ∑ q' : {q' : Fin n × Fin m // Cols q'.2}, ∑ u : Fin (ν q'.1),
        ((Finsupp.single (Sum.inr (Sum.inl (q'.1.1, G q' u)) : Var n m q) 1) (Sum.inl p) +
         (Finsupp.single (Sum.inr (Sum.inr (G q' u, q'.1.2)) : Var n m q) 1) (Sum.inl p)) = 0 := by
      apply Finset.sum_eq_zero; intro q' _
      apply Finset.sum_eq_zero; intro u _
      simp [Finsupp.single_eq_of_ne]
    rw [h2, add_zero]
    split_ifs with hp
    · symm
      apply Finset.sum_eq_zero
      intro q' _
      rw [Finsupp.single_eq_of_ne]
      intro heq
      have : q'.1 = p := Sum.inl.inj heq.symm
      exact q'.2 (this.symm ▸ hp)
    · symm
      rw [Finset.sum_eq_single (⟨p, hp⟩ : {q' : Fin n × Fin m // ¬ Cols q'.2})]
      · simp
      · intro q' _ hqp
        rw [Finsupp.single_eq_of_ne]
        intro heq
        exact hqp (Subtype.ext (Sum.inl.inj heq.symm))
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · change (∑ j : Fin m, entryCount Cols ν G t (i, j)) = _
    have h1 : ∑ q' : {q' : Fin n × Fin m // ¬ Cols q'.2},
        (Finsupp.single (Sum.inl q'.1 : Var n m q) (ν q'.1)) (Sum.inr (Sum.inl (i, t))) = 0 :=
      Finset.sum_eq_zero fun q' _ => by simp [Finsupp.single_eq_of_ne]
    rw [h1, zero_add]
    have h2 : ∀ q' : {q' : Fin n × Fin m // Cols q'.2},
        ∑ u : Fin (ν q'.1),
          ((Finsupp.single (Sum.inr (Sum.inl (q'.1.1, G q' u)) : Var n m q) 1) (Sum.inr (Sum.inl (i, t))) +
           (Finsupp.single (Sum.inr (Sum.inr (G q' u, q'.1.2)) : Var n m q) 1) (Sum.inr (Sum.inl (i, t)))) =
        if q'.1.1 = i then entryCount Cols ν G t q'.1 else 0 := by
      intro q'
      simp only [Finsupp.single_apply, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
        add_zero, Prod.mk.injEq]
      by_cases hqi : q'.1.1 = i
      · rw [if_pos hqi, entryCount_apply, dif_pos q'.2, Finset.card_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [hqi, eq_comm]
      · simp [hqi]
    simp_rw [h2]
    have hsub : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin m => Cols p.2),
        (if p.1 = i then entryCount Cols ν G t p else 0) =
        ∑ q' : {q' : Fin n × Fin m // Cols q'.2},
          (if q'.1.1 = i then entryCount Cols ν G t q'.1 else 0) :=
      Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin m => Cols p.2)
        (fun p => by simp) (fun p => if p.1 = i then entryCount Cols ν G t p else 0)
    rw [← hsub]
    have hnot : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin m => ¬ Cols p.2),
        (if p.1 = i then entryCount Cols ν G t p else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hnp := (Finset.mem_filter.mp hp).2
      simp [entryCount_apply, hnp]
    have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin n × Fin m => Cols p.2)
      (fun p => if p.1 = i then entryCount Cols ν G t p else 0)
    rw [hnot, add_zero] at htot
    rw [htot, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      apply Finset.sum_eq_zero; intro j _; simp [hi']
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · change (∑ i : Fin n, entryCount Cols ν G t (i, j)) = _
    have h1 : ∑ q' : {q' : Fin n × Fin m // ¬ Cols q'.2},
        (Finsupp.single (Sum.inl q'.1 : Var n m q) (ν q'.1)) (Sum.inr (Sum.inr (t, j))) = 0 :=
      Finset.sum_eq_zero fun q' _ => by simp [Finsupp.single_eq_of_ne]
    rw [h1, zero_add]
    have h2 : ∀ q' : {q' : Fin n × Fin m // Cols q'.2},
        ∑ u : Fin (ν q'.1),
          ((Finsupp.single (Sum.inr (Sum.inl (q'.1.1, G q' u)) : Var n m q) 1) (Sum.inr (Sum.inr (t, j))) +
           (Finsupp.single (Sum.inr (Sum.inr (G q' u, q'.1.2)) : Var n m q) 1) (Sum.inr (Sum.inr (t, j)))) =
        if q'.1.2 = j then entryCount Cols ν G t q'.1 else 0 := by
      intro q'
      simp only [Finsupp.single_apply, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
        zero_add, Prod.mk.injEq]
      by_cases hqj : q'.1.2 = j
      · rw [if_pos hqj, entryCount_apply, dif_pos q'.2, Finset.card_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [hqj, eq_comm]
      · simp [hqj]
    simp_rw [h2]
    have hsub : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin m => Cols p.2),
        (if p.2 = j then entryCount Cols ν G t p else 0) =
        ∑ q' : {q' : Fin n × Fin m // Cols q'.2},
          (if q'.1.2 = j then entryCount Cols ν G t q'.1 else 0) :=
      Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin m => Cols p.2)
        (fun p => by simp) (fun p => if p.2 = j then entryCount Cols ν G t p else 0)
    rw [← hsub]
    have hnot : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin m => ¬ Cols p.2),
        (if p.2 = j then entryCount Cols ν G t p else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hnp := (Finset.mem_filter.mp hp).2
      simp [entryCount_apply, hnp]
    have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin n × Fin m => Cols p.2)
      (fun p => if p.2 = j then entryCount Cols ν G t p else 0)
    rw [hnot, add_zero] at htot
    rw [htot, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      apply Finset.sum_eq_zero; intro i _; simp [hj']
    · intro hm; exact absurd (Finset.mem_univ j) hm

lemma prod_monomial_one {ι α : Type*} {K : Type*} [CommSemiring K]
    (s : Finset α) (f : α → ι →₀ ℕ) :
    ∏ x ∈ s, (MvPolynomial.monomial (f x) (1 : K)) =
      MvPolynomial.monomial (∑ x ∈ s, f x) (1 : K) := by
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, MvPolynomial.monomial_mul, mul_one]

lemma rankHom_monomial (K : Type) [CommRing K] {n m q : ℕ}
    (Cols : Fin m → Prop) (ν : (Fin n × Fin m) →₀ ℕ) :
    rankHom K Cols q (MvPolynomial.monomial ν 1) =
      ∑ G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q,
        MvPolynomial.monomial (monOf Cols ν G) (1 : K) := by
  have hmon : (MvPolynomial.monomial ν (1 : K)) =
      ∏ p : Fin n × Fin m, (MvPolynomial.X p : MvPolynomial (Fin n × Fin m) K) ^ (ν p) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) fun p _ hp => by
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  rw [hmon, map_prod]
  simp_rw [map_pow]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin n × Fin m => ¬ Cols p.2)]
  have hnot_eq : (Finset.univ.filter fun p : Fin n × Fin m => ¬ ¬ Cols p.2) =
      Finset.univ.filter fun p : Fin n × Fin m => Cols p.2 := by
    ext p; simp
  rw [hnot_eq]
  have hsub1 : ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin m => ¬ Cols p.2),
      rankHom K Cols q (MvPolynomial.X p) ^ ν p =
      ∏ p : {p : Fin n × Fin m // ¬ Cols p.2}, rankHom K Cols q (MvPolynomial.X p.1) ^ ν p.1 :=
    Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin m => ¬ Cols p.2)
      (fun p => by simp) (fun p => rankHom K Cols q (MvPolynomial.X p) ^ ν p)
  have hsub2 : ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin m => Cols p.2),
      rankHom K Cols q (MvPolynomial.X p) ^ ν p =
      ∏ p : {p : Fin n × Fin m // Cols p.2}, rankHom K Cols q (MvPolynomial.X p.1) ^ ν p.1 :=
    Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin m => Cols p.2)
      (fun p => by simp) (fun p => rankHom K Cols q (MvPolynomial.X p) ^ ν p)
  rw [hsub1, hsub2]
  have hout : ∏ p : {p : Fin n × Fin m // ¬ Cols p.2},
      rankHom K Cols q (MvPolynomial.X p.1) ^ ν p.1 =
      MvPolynomial.monomial
        (∑ p : {p : Fin n × Fin m // ¬ Cols p.2}, Finsupp.single (Sum.inl p.1) (ν p.1)) (1 : K) := by
    rw [← prod_monomial_one]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [rankHom, aeval_X, if_neg p.2, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  have hin : ∏ p : {p : Fin n × Fin m // Cols p.2},
      rankHom K Cols q (MvPolynomial.X p.1) ^ ν p.1 =
      ∑ G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q,
        MvPolynomial.monomial
          (∑ p : {p : Fin n × Fin m // Cols p.2}, ∑ u : Fin (ν p.1),
            (Finsupp.single (Sum.inr (Sum.inl (p.1.1, G p u))) 1 +
             Finsupp.single (Sum.inr (Sum.inr (G p u, p.1.2))) 1)) (1 : K) := by
    have hstep : ∀ p : {p : Fin n × Fin m // Cols p.2},
        rankHom K Cols q (MvPolynomial.X p.1) ^ ν p.1 =
        ∑ g : Fin (ν p.1) → Fin q,
          ∏ u : Fin (ν p.1),
            MvPolynomial.monomial
              (Finsupp.single (Sum.inr (Sum.inl (p.1.1, g u))) 1 +
               Finsupp.single (Sum.inr (Sum.inr (g u, p.1.2))) 1) (1 : K) := by
      intro p
      simp only [rankHom, aeval_X, p.2, ↓reduceIte]
      have hpow : (∑ t : Fin q,
          (MvPolynomial.X (Sum.inr (Sum.inl (p.1.1, t))) : MvPolynomial (Var n m q) K) *
          MvPolynomial.X (Sum.inr (Sum.inr (t, p.1.2)))) ^ ν p.1 =
          ∏ _u : Fin (ν p.1), ∑ t : Fin q,
            MvPolynomial.monomial
              (Finsupp.single (Sum.inr (Sum.inl (p.1.1, t))) 1 +
               Finsupp.single (Sum.inr (Sum.inr (t, p.1.2))) 1) (1 : K) := by
        rw [Finset.prod_const, Finset.card_fin]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      rw [hpow, Fintype.prod_sum]
    simp_rw [hstep]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    simp_rw [prod_monomial_one]
  rw [hout, hin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [MvPolynomial.monomial_mul, mul_one, ← monOf_eq_sum]

lemma exists_chain_of_rankHom_eq_zero (K : Type) [Field K] {n m q : ℕ}
    (π : Fin m ≃ Fin m) (Cols : Fin m → Prop)
    (f : MvPolynomial (Fin n × Fin m) K)
    (hf0 : rankHom K Cols q f = 0)
    (μ : (Fin n × Fin m) →₀ ℕ) (hμ_supp : μ ∈ f.support)
    (hμ_max : ∀ ν ∈ f.support, monLe π ν μ) :
    ∃ (a : Fin (q + 1) → Fin n) (b : Fin (q + 1) → Fin m),
      StrictMono a ∧ StrictMono (π ∘ b) ∧
      (∀ t, Cols (b t)) ∧ (∀ t, 1 ≤ μ (a t, b t)) := by
  by_contra hno
  let P : Fin n × Fin m → Prop := fun p => Cols p.2 ∧ 1 ≤ μ p
  have hnoP : ¬ ∃ (a : Fin (q + 1) → Fin n) (b : Fin (q + 1) → Fin m),
      StrictMono a ∧ StrictMono (π ∘ b) ∧ ∀ t, P (a t, b t) := by
    rintro ⟨a, b, ha, hb, hP⟩
    exact hno ⟨a, b, ha, hb, fun t => (hP t).1, fun t => (hP t).2⟩
  let Gstar : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (μ p.1) → Fin q :=
    fun p u => ⟨chainLen π P p.1.1.val p.1.2,
      chainLen_lt_of_no_chain π P hnoP ⟨p.2, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)⟩⟩
  let Mstar : Var n m q →₀ ℕ := monOf Cols μ Gstar
  have hcoeff0 : MvPolynomial.coeff Mstar (rankHom K Cols q f) = 0 := by
    rw [hf0, MvPolynomial.coeff_zero]
  have hf_sum : f = ∑ ν ∈ f.support, MvPolynomial.coeff ν f • MvPolynomial.monomial ν (1 : K) := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hcoeff_expand : MvPolynomial.coeff Mstar (rankHom K Cols q f) =
      ∑ ν ∈ f.support, MvPolynomial.coeff ν f *
        ∑ G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q,
          if monOf Cols ν G = Mstar then (1 : K) else 0 := by
    conv_lhs => rw [hf_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, rankHom_monomial, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_sum]
    congr 1
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [MvPolynomial.coeff_monomial]
  have hunique : ∀ ν ∈ f.support,
      ∀ G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q,
      monOf Cols ν G = Mstar →
      ν = μ ∧ ∀ t : Fin q, entryCount Cols ν G t = entryCount Cols μ Gstar t := by
    intro ν hν G hGM
    have hout : ∀ p : Fin n × Fin m, ¬ Cols p.2 → ν p = μ p := by
      intro p hp
      have := congrArg (fun d => d (Sum.inl p)) hGM
      simpa [monOf, Mstar, hp] using this
    have hle_t : ∀ t : Fin q, monLe π (entryCount Cols μ Gstar t) (entryCount Cols ν G t) := by
      intro t
      refine antichain_transport π (entryCount Cols μ Gstar t) (entryCount Cols ν G t) ?_ ?_ ?_
      · intro p₁ p₂ h1 h2 ⟨hi, hj⟩
        have h1' : ∃ hp₁ : Cols p₁.2, ∃ u₁ : Fin (μ p₁), Gstar ⟨p₁, hp₁⟩ u₁ = t := by
          simp only [entryCount_apply] at h1
          split_ifs at h1 with hp₁
          · obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp h1
            exact ⟨hp₁, u₁, (Finset.mem_filter.mp hu₁).2⟩
          · omega
        have h2' : ∃ hp₂ : Cols p₂.2, ∃ u₂ : Fin (μ p₂), Gstar ⟨p₂, hp₂⟩ u₂ = t := by
          simp only [entryCount_apply] at h2
          split_ifs at h2 with hp₂
          · obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp h2
            exact ⟨hp₂, u₂, (Finset.mem_filter.mp hu₂).2⟩
          · omega
        rcases h1' with ⟨hp₁, u₁, hu₁⟩
        rcases h2' with ⟨hp₂, u₂, hu₂⟩
        have hP₁ : P p₁ := ⟨hp₁, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u₁.isLt)⟩
        have hlt := chainLen_lt_of_edge π P hP₁ hi hj
        have h1eq : chainLen π P p₁.1.val p₁.2 = t.val := congrArg Fin.val hu₁
        have h2eq : chainLen π P p₂.1.val p₂.2 = t.val := congrArg Fin.val hu₂
        omega
      · intro i
        have := congrArg (fun d => d (Sum.inr (Sum.inl (i, t)))) hGM
        simpa [monOf, Mstar] using this
      · intro j
        have := congrArg (fun d => d (Sum.inr (Sum.inr (t, j)))) hGM
        simpa [monOf, Mstar] using this
    let μ_out : (Fin n × Fin m) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun p => if Cols p.2 then 0 else μ p
    have hμ_decomp : μ = μ_out + ∑ t : Fin q, entryCount Cols μ Gstar t := by
      ext p
      rw [Finsupp.add_apply, sum_entryCount]
      change μ p = (if Cols p.2 then 0 else μ p) + (if Cols p.2 then μ p else 0)
      split_ifs <;> omega
    have hν_decomp : ν = μ_out + ∑ t : Fin q, entryCount Cols ν G t := by
      ext p
      rw [Finsupp.add_apply, sum_entryCount]
      change ν p = (if Cols p.2 then 0 else μ p) + (if Cols p.2 then ν p else 0)
      split_ifs with hp
      · omega
      · rw [hout p hp]; omega
    have hsum_le : monLe π (∑ t : Fin q, entryCount Cols μ Gstar t)
        (∑ t : Fin q, entryCount Cols ν G t) :=
      monLe_sum π Finset.univ _ _ (fun t _ => hle_t t)
    have hμ_le_ν : monLe π μ ν := by
      rw [hμ_decomp, hν_decomp]
      exact monLe_add π (monLe_refl π μ_out) hsum_le
    have hνeq : ν = μ := monLe_antisymm π (hμ_max ν hν) hμ_le_ν
    refine ⟨hνeq, ?_⟩
    have hsum_eq : ∑ t : Fin q, entryCount Cols μ Gstar t =
        ∑ t : Fin q, entryCount Cols ν G t := by
      have htmp : μ_out + ∑ t : Fin q, entryCount Cols μ Gstar t =
          μ_out + ∑ t : Fin q, entryCount Cols ν G t := by
        rw [← hμ_decomp, ← hν_decomp, hνeq]
      exact add_left_cancel htmp
    intro t
    exact (monLe_sum_eq π Finset.univ _ _ (fun s _ => hle_t s) hsum_eq t (Finset.mem_univ t)).symm
  have hval : MvPolynomial.coeff Mstar (rankHom K Cols q f) = MvPolynomial.coeff μ f := by
    rw [hcoeff_expand]
    rw [Finset.sum_eq_single μ]
    · suffices hinner : (∑ G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (μ p.1) → Fin q,
          if monOf Cols μ G = Mstar then (1 : K) else 0) = 1 by
        rw [hinner, mul_one]
      rw [Finset.sum_eq_single Gstar]
      · simp [Mstar]
      · intro G _ hGne
        rw [if_neg]
        intro hGM
        apply hGne
        have hentry := (hunique μ hμ_supp G hGM).2
        funext p u
        set t := G p u
        have hpos : 0 < entryCount Cols μ G t p.1 := by
          simp only [entryCount_apply, p.2, ↓reduceDIte]
          exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        rw [hentry t] at hpos
        simp only [entryCount_apply, p.2, ↓reduceDIte] at hpos
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        have hvt : Gstar p v = t := (Finset.mem_filter.mp hv).2
        have hconst : Gstar p u = Gstar p v := by
          ext; rfl
        exact hvt.symm.trans hconst.symm
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ν hν hνμ
      suffices hinner : (∑ G : (p : {p : Fin n × Fin m // Cols p.2}) → Fin (ν p.1) → Fin q,
          if monOf Cols ν G = Mstar then (1 : K) else 0) = 0 by
        rw [hinner, mul_zero]
      apply Finset.sum_eq_zero
      intro G _
      rw [if_neg]
      intro hGM
      exact hνμ (hunique ν hν G hGM).1
    · intro hm; exact absurd hμ_supp hm
  rw [hval] at hcoeff0
  exact (MvPolynomial.mem_support_iff.mp hμ_supp) hcoeff0

end RankHomAndChainTheorem

section ProductLeadingAndMain

lemma coeff_mul_leading (K : Type) [CommRing K] {n m : ℕ} (π : Fin m ≃ Fin m)
    {g₁ g₂ : MvPolynomial (Fin n × Fin m) K}
    {δ₁ δ₂ : (Fin n × Fin m) →₀ ℕ}
    (hc₁ : MvPolynomial.coeff δ₁ g₁ = 1) (hs₁ : ∀ ν ∈ g₁.support, monLe π ν δ₁)
    (hc₂ : MvPolynomial.coeff δ₂ g₂ = 1) (hs₂ : ∀ ν ∈ g₂.support, monLe π ν δ₂) :
    MvPolynomial.coeff (δ₁ + δ₂) (g₁ * g₂) = 1 ∧
    ∀ ν ∈ (g₁ * g₂).support, monLe π ν (δ₁ + δ₂) := by
  constructor
  · rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (δ₁, δ₂)]
    · rw [hc₁, hc₂, mul_one]
    · intro x hx hne
      by_cases h1 : MvPolynomial.coeff x.1 g₁ = 0
      · rw [h1, zero_mul]
      · by_cases h2 : MvPolynomial.coeff x.2 g₂ = 0
        · rw [h2, mul_zero]
        · exfalso
          have hx1 := hs₁ x.1 (MvPolynomial.mem_support_iff.mpr h1)
          have hx2 := hs₂ x.2 (MvPolynomial.mem_support_iff.mpr h2)
          have hsum : x.1 + x.2 = δ₁ + δ₂ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have ⟨e1, e2⟩ := monLe_add_eq_iff π hx1 hx2 hsum
          exact hne (Prod.ext e1 e2)
    · intro hm
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm
      exact False.elim (hm rfl)
  · intro ν hν
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hν
    obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
    have h1 : x.1 ∈ g₁.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxne)
    have h2 : x.2 ∈ g₂.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxne)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    exact monLe_add π (hs₁ x.1 h1) (hs₂ x.2 h2)

lemma monomial_mul_leading (K : Type) [CommRing K] {n m : ℕ} (π : Fin m ≃ Fin m)
    {g : MvPolynomial (Fin n × Fin m) K}
    {δ e μ : (Fin n × Fin m) →₀ ℕ} (c : K)
    (he : e + δ = μ)
    (hc : MvPolynomial.coeff δ g = 1)
    (hs : ∀ ν ∈ g.support, monLe π ν δ) :
    MvPolynomial.coeff μ (MvPolynomial.monomial e c * g) = c ∧
    ∀ ν ∈ (MvPolynomial.monomial e c * g).support, monLe π ν μ := by
  constructor
  · rw [← he, MvPolynomial.coeff_monomial_mul, hc, mul_one]
  · intro ν hν
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hν
    obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
    have h1 : MvPolynomial.coeff x.1 (MvPolynomial.monomial e c) ≠ 0 := left_ne_zero_of_mul hxne
    have h2 : x.2 ∈ g.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxne)
    rw [MvPolynomial.coeff_monomial] at h1
    have hx1 : x.1 = e := by
      by_contra hne
      exact h1 (if_neg (Ne.symm hne))
    have hsum : e + x.2 = ν := by
      rw [← hx1]
      exact Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [← hsum, ← he]
    exact monLe_add π (monLe_refl π e) (hs x.2 h2)

theorem main_proof (K : Type) [Field K] (n m k : ℕ) (hnm : n ≤ m) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ c : Fin n → Fin m,
        (∀ j, (c j : ℕ) + 1 ≠ k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, c j))} ⊓
      Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ (r : Fin k → Fin n) (c : Fin k → Fin m),
        (∀ j, (c j : ℕ) < k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin k => MvPolynomial.X (r i, c j))} =
    Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ c : Fin n → Fin m,
        (∀ j, (c j : ℕ) + 1 ≠ k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, c j))} *
      Ideal.span {p : MvPolynomial (Fin n × Fin m) K | ∃ (r : Fin k → Fin n) (c : Fin k → Fin m),
        (∀ j, (c j : ℕ) < k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin k => MvPolynomial.X (r i, c j))} := by
  let S₁ : Set (MvPolynomial (Fin n × Fin m) K) :=
    {p | ∃ c : Fin n → Fin m,
      (∀ j, (c j : ℕ) + 1 ≠ k) ∧
      p = Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, c j))}
  let S₂ : Set (MvPolynomial (Fin n × Fin m) K) :=
    {p | ∃ (r : Fin k → Fin n) (c : Fin k → Fin m),
      (∀ j, (c j : ℕ) < k) ∧
      p = Matrix.det (Matrix.of fun i j : Fin k => MvPolynomial.X (r i, c j))}
  let J₁ := Ideal.span S₁
  let J₂ := Ideal.span S₂
  change J₁ ⊓ J₂ = J₁ * J₂
  refine le_antisymm ?_ Ideal.mul_le_inf
  have hkm : k ≤ m := le_trans hkn hnm
  let π : Fin m ≃ Fin m := colPerm m k hk1 hkm
  let Cols₁ : Fin m → Prop := fun j => (j : ℕ) + 1 ≠ k
  let Cols₂ : Fin m → Prop := fun j => (j : ℕ) < k
  have hn1 : 1 ≤ n := le_trans hk1 hkn
  obtain ⟨q₁, hq₁⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨q₂, hq₂⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hJ₁_ker : ∀ f ∈ J₁, rankHom K Cols₁ q₁ f = 0 := by
    intro f hf
    have hle : J₁ ≤ RingHom.ker (rankHom K Cols₁ q₁).toRingHom := by
      rw [Ideal.span_le]
      rintro p ⟨c, hc, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change rankHom K Cols₁ q₁
        (Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, c j))) = 0
      subst hq₁
      exact rankHom_det_eq_zero K Cols₁ id c hc
    exact hle hf
  have hJ₂_ker : ∀ f ∈ J₂, rankHom K Cols₂ q₂ f = 0 := by
    intro f hf
    have hle : J₂ ≤ RingHom.ker (rankHom K Cols₂ q₂).toRingHom := by
      rw [Ideal.span_le]
      rintro p ⟨r, c, hc, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change rankHom K Cols₂ q₂
        (Matrix.det (Matrix.of fun i j : Fin k => MvPolynomial.X (r i, c j))) = 0
      subst hq₂
      exact rankHom_det_eq_zero K Cols₂ r c hc
    exact hle hf
  by_contra hnotle
  rw [SetLike.not_le_iff_exists] at hnotle
  let Bad : Set ((Fin n × Fin m) →₀ ℕ) :=
    {μ | ∃ f ∈ J₁ ⊓ J₂, f ∉ J₁ * J₂ ∧ μ ∈ f.support ∧ ∀ ν ∈ f.support, monLe π ν μ}
  have hBad : Bad.Nonempty := by
    rcases hnotle with ⟨f, hf_inf, hf_notmul⟩
    have hfne : f ≠ 0 := by
      intro h0; subst h0; exact hf_notmul (Ideal.zero_mem _)
    have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hfne
    obtain ⟨μ, hμs, hμmax⟩ := exists_max_finset π f.support hsupp
    exact ⟨μ, f, hf_inf, hf_notmul, hμs, hμmax⟩
  let μ := (monLt_wf (n := n) π).min Bad hBad
  have hμ_mem : μ ∈ Bad := (monLt_wf (n := n) π).min_mem Bad hBad
  have hμ_min : ∀ μ' ∈ Bad, ¬ monLt π μ' μ := fun μ' hμ' =>
    (monLt_wf (n := n) π).not_lt_min Bad hμ'
  rcases hμ_mem with ⟨f, hf_inf, hf_notmul, hμ_supp, hμ_max⟩
  have hf1 : f ∈ J₁ := hf_inf.1
  have hf2 : f ∈ J₂ := hf_inf.2
  -- Extract n-chain in Cols₁
  have hchain1 : ∃ (a₁ : Fin n → Fin n) (b₁ : Fin n → Fin m),
      StrictMono a₁ ∧ StrictMono (π ∘ b₁) ∧
      (∀ t, Cols₁ (b₁ t)) ∧ (∀ t, 1 ≤ μ (a₁ t, b₁ t)) := by
    obtain ⟨a', b', ha', hb', hC', hμ'⟩ :=
      exists_chain_of_rankHom_eq_zero K π Cols₁ f (hJ₁_ker f hf1) μ hμ_supp hμ_max
    let e : Fin n ≃o Fin (q₁ + 1) := Fin.castOrderIso hq₁
    exact ⟨a' ∘ e, b' ∘ e, ha'.comp e.strictMono, hb'.comp e.strictMono,
      fun t => hC' (e t), fun t => hμ' (e t)⟩
  -- Extract k-chain in Cols₂
  have hchain2 : ∃ (a₂ : Fin k → Fin n) (b₂ : Fin k → Fin m),
      StrictMono a₂ ∧ StrictMono (π ∘ b₂) ∧
      (∀ t, Cols₂ (b₂ t)) ∧ (∀ t, 1 ≤ μ (a₂ t, b₂ t)) := by
    obtain ⟨a', b', ha', hb', hC', hμ'⟩ :=
      exists_chain_of_rankHom_eq_zero K π Cols₂ f (hJ₂_ker f hf2) μ hμ_supp hμ_max
    let e : Fin k ≃o Fin (q₂ + 1) := Fin.castOrderIso hq₂
    exact ⟨a' ∘ e, b' ∘ e, ha'.comp e.strictMono, hb'.comp e.strictMono,
      fun t => hC' (e t), fun t => hμ' (e t)⟩
  rcases hchain1 with ⟨a₁, b₁, ha₁, hb₁, hC₁, hμ₁⟩
  rcases hchain2 with ⟨a₂, b₂, ha₂, hb₂, hC₂, hμ₂⟩
  have ha₁_id : a₁ = id := funext (strictMono_fin_eq_id ha₁)
  subst ha₁_id
  let g₁ : MvPolynomial (Fin n × Fin m) K :=
    Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, b₁ j))
  let g₂ : MvPolynomial (Fin n × Fin m) K :=
    Matrix.det (Matrix.of fun s t : Fin k => MvPolynomial.X (a₂ s, b₂ t))
  have hg₁ : g₁ ∈ J₁ := Ideal.subset_span ⟨b₁, hC₁, rfl⟩
  have hg₂ : g₂ ∈ J₂ := Ideal.subset_span ⟨a₂, b₂, hC₂, rfl⟩
  let δ₁ := dPerm (id : Fin n → Fin n) b₁ 1
  let δ₂ := dPerm a₂ b₂ 1
  have hc₁ : MvPolynomial.coeff δ₁ g₁ = 1 :=
    minor_det_coeff_diag K π strictMono_id hb₁
  have hs₁ : ∀ ν ∈ g₁.support, monLe π ν δ₁ :=
    fun ν hν => minor_det_support_le K π strictMono_id hb₁ hν
  have hc₂ : MvPolynomial.coeff δ₂ g₂ = 1 :=
    minor_det_coeff_diag K π ha₂ hb₂
  have hs₂ : ∀ ν ∈ g₂.support, monLe π ν δ₂ :=
    fun ν hν => minor_det_support_le K π ha₂ hb₂ hν
  -- Disjointness of δ₁ and δ₂, hence δ₁ + δ₂ ≤ μ
  have hle_μ : δ₁ + δ₂ ≤ μ := by
    intro x
    rw [Finsupp.add_apply]
    change dPerm id b₁ 1 x + dPerm a₂ b₂ 1 x ≤ μ x
    rcases x with ⟨i, j⟩
    rw [dPerm_apply Function.injective_id, dPerm_apply ha₂.injective]
    by_cases h1 : ∃ s : Fin n, id s = i ∧ b₁ ((1 : Equiv.Perm (Fin n)) s) = j
    · by_cases h2 : ∃ t : Fin k, a₂ t = i ∧ b₂ ((1 : Equiv.Perm (Fin k)) t) = j
      · exfalso
        rcases h1 with ⟨i', hi', hj1⟩
        rcases h2 with ⟨t, ha2t, hj2⟩
        simp only [id_eq, Equiv.Perm.one_apply] at hi' hj1 hj2
        subst hi'
        have hj_ne : (j : ℕ) + 1 ≠ k := hj1 ▸ hC₁ i'
        have hj_lt : (j : ℕ) < k := hj2 ▸ hC₂ t
        have hj_lt_pred : (j : ℕ) < k - 1 := by omega
        have hπj : (π j : ℕ) = (j : ℕ) + 1 := colPerm_val_lt hk1 hkm hj_lt_pred
        have hπb₁ : (i' : ℕ) + 1 ≤ (π (b₁ i') : ℕ) :=
          strictMono_val_ge_succ hb₁ (fun s => colPerm_val_ne_zero hk1 hkm (hC₁ s)) i'
        have hπb₂ : (π (b₂ t) : ℕ) = (t : ℕ) :=
          strictMono_fin_lt_eq hb₂ (fun s => colPerm_val_lt_k hk1 hkm (hC₂ s)) t
        have ha2_ge : (t : ℕ) ≤ (a₂ t : ℕ) := strictMono_val_ge ha₂ t
        rw [hj1, hπj] at hπb₁
        rw [hj2, hπj] at hπb₂
        rw [ha2t] at ha2_ge
        omega
      · rw [if_pos h1, if_neg h2, add_zero]
        rcases h1 with ⟨i', hi', hj1⟩
        simp only [id_eq, Equiv.Perm.one_apply] at hi' hj1
        subst hi'; subst hj1
        simpa using hμ₁ i'
    · by_cases h2 : ∃ t : Fin k, a₂ t = i ∧ b₂ ((1 : Equiv.Perm (Fin k)) t) = j
      · rw [if_neg h1, if_pos h2, zero_add]
        rcases h2 with ⟨t, ha2t, hj2⟩
        simp only [Equiv.Perm.one_apply] at hj2
        subst ha2t; subst hj2
        simpa using hμ₂ t
      · rw [if_neg h1, if_neg h2]
        exact Nat.zero_le _
  let e : (Fin n × Fin m) →₀ ℕ := μ - (δ₁ + δ₂)
  have he : e + (δ₁ + δ₂) = μ := tsub_add_cancel_of_le hle_μ
  have ⟨hprod_c, hprod_s⟩ := coeff_mul_leading K π hc₁ hs₁ hc₂ hs₂
  let h : MvPolynomial (Fin n × Fin m) K :=
    MvPolynomial.monomial e (MvPolynomial.coeff μ f) * (g₁ * g₂)
  have ⟨hh_c, hh_s⟩ := monomial_mul_leading K π (MvPolynomial.coeff μ f) he hprod_c hprod_s
  have hh_mem : h ∈ J₁ * J₂ := Ideal.mul_mem_left (J₁ * J₂) _ (Ideal.mul_mem_mul hg₁ hg₂)
  let f' := f - h
  have hf'_inf : f' ∈ J₁ ⊓ J₂ := Ideal.sub_mem _ hf_inf (Ideal.mul_le_inf hh_mem)
  have hf'_notmul : f' ∉ J₁ * J₂ := by
    intro hmem
    apply hf_notmul
    have : f = f' + h := by simp [f']
    rw [this]
    exact Ideal.add_mem _ hmem hh_mem
  have hf'_ne : f' ≠ 0 := by
    intro h0; rw [h0] at hf'_notmul; exact hf'_notmul (Ideal.zero_mem _)
  obtain ⟨μ', hμ's, hμ'max⟩ := exists_max_finset π f'.support
    (MvPolynomial.support_nonempty.mpr hf'_ne)
  have hμ'_bad : μ' ∈ Bad := ⟨f', hf'_inf, hf'_notmul, hμ's, hμ'max⟩
  have hμ'_lt : monLt π μ' μ := by
    have hcoeff_ne : MvPolynomial.coeff μ' f' ≠ 0 := MvPolynomial.mem_support_iff.mp hμ's
    have hne : μ' ≠ μ := by
      intro heq
      rw [heq] at hcoeff_ne
      simp [f', h, hh_c] at hcoeff_ne
    have hle : monLe π μ' μ := by
      rw [MvPolynomial.coeff_sub] at hcoeff_ne
      by_cases h1 : MvPolynomial.coeff μ' f = 0
      · have h2 : MvPolynomial.coeff μ' h ≠ 0 := by
          intro h2; simp [h1, h2] at hcoeff_ne
        exact hh_s μ' (MvPolynomial.mem_support_iff.mpr h2)
      · exact hμ_max μ' (MvPolynomial.mem_support_iff.mpr h1)
    rcases hle with heq | hlt
    · exact absurd heq hne
    · exact hlt
  exact hμ_min μ' hμ'_bad hμ'_lt

end ProductLeadingAndMain

end Mo364189

theorem OMA.solution : type_of% @OMA.S_mo_364189.main :=
  Mo364189.main_proof
