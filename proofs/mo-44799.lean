import OMAStatements.S_mo_44799
import Mathlib

namespace OMA.Sol44799
open OMA.S_mo_44799

lemma erase1 {A : Type*} [Monoid A] (l : List A) (i : ℕ) (hi : i < l.length) (h : l[i] = 1) :
    l.prod = (l.eraseIdx i).prod := by
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  rw [List.eraseIdx_eq_take_drop_succ, List.prod_append, List.prod_append, List.prod_cons, h,
    one_mul]

lemma adj {A : Type*} [Monoid A] {r : ℕ} (z : Fin r → A) (p q : Fin r) (h : q.val = p.val + 1)
    (hz : z p = 1) :
    (List.ofFn (z ∘ Equiv.swap p q)).prod = (List.ofFn z).prod := by
  have hpq : p ≠ q := by
    intro e; subst e; omega
  rw [erase1 (List.ofFn z) p.val (by simp) (by simpa using hz),
    erase1 (List.ofFn (z ∘ Equiv.swap p q)) q.val (by simp) (by simp [hz])]
  congr 1
  apply List.ext_getElem
  · simp [List.length_eraseIdx]
  · intro j h1 h2
    simp only [List.getElem_eraseIdx, List.getElem_ofFn, Function.comp_apply]
    have hj : j < r := by simp [List.length_eraseIdx] at h1; omega
    by_cases hjp : j < p.val
    · have hjq : j < q.val := by omega
      rw [dif_pos hjp, dif_pos hjq]
      congr 1
      apply Equiv.swap_apply_of_ne_of_ne
      · intro e; have := congrArg Fin.val e; simp at this; omega
      · intro e; have := congrArg Fin.val e; simp at this; omega
    · rw [dif_neg hjp]
      by_cases hjq : j < q.val
      · rw [dif_pos hjq]
        have : j = p.val := by omega
        have e1 : (⟨j, by omega⟩ : Fin r) = p := Fin.ext this
        have e2 : (⟨j + 1, by omega⟩ : Fin r) = q := Fin.ext (by simp; omega)
        simp only [e1, e2, Equiv.swap_apply_left]
      · rw [dif_neg hjq]
        congr 1
        apply Equiv.swap_apply_of_ne_of_ne
        · intro e; have := congrArg Fin.val e; simp at this; omega
        · intro e; have := congrArg Fin.val e; simp at this; omega


lemma adj2 {A : Type*} [Monoid A] {r : ℕ} (z : Fin r → A) (p q : Fin r)
    (h : q.val = p.val + 1 ∨ p.val = q.val + 1) (hz : z p = 1) :
    (List.ofFn (z ∘ Equiv.swap p q)).prod = (List.ofFn z).prod := by
  rcases h with h | h
  · exact adj z p q h hz
  · have h2 : (z ∘ Equiv.swap p q) q = 1 := by simpa using hz
    have := adj (z ∘ Equiv.swap p q) q p h h2
    rw [← this]
    congr 2
    ext i
    simp [Equiv.swap_comm q p]

def nb {r : ℕ} (hr : Even r) (p : Fin r) : Fin r :=
  ⟨if p.val % 2 = 0 then p.val + 1 else p.val - 1, by
    obtain ⟨m, hm⟩ := hr
    have := p.2
    split_ifs <;> omega⟩

lemma nb_nb {r : ℕ} (hr : Even r) (p : Fin r) : nb hr (nb hr p) = p := by
  obtain ⟨m, hm⟩ := hr
  apply Fin.ext
  have := p.2
  simp only [nb]
  split_ifs <;> omega

lemma nb_ne {r : ℕ} (hr : Even r) (p : Fin r) : nb hr p ≠ p := by
  intro e
  have := congrArg Fin.val e
  obtain ⟨m, hm⟩ := hr
  have := p.2
  simp only [nb] at *
  split_ifs at * <;> omega

lemma nb_adj {r : ℕ} (hr : Even r) (p : Fin r) :
    (nb hr p).val = p.val + 1 ∨ p.val = (nb hr p).val + 1 := by
  have := p.2
  simp only [nb]
  split_ifs <;> omega

lemma key {A : Type*} [Ring A] {r : ℕ} (hr : Even r) (y : Fin r → A) (j : Fin r) (hj : y j = 1) :
    stdPoly y = 0 := by
  unfold stdPoly
  refine Finset.sum_ninvolution (fun σ : Equiv.Perm (Fin r) =>
    σ * Equiv.swap (σ⁻¹ j) (nb hr (σ⁻¹ j))) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro σ
    have hne := nb_ne hr (σ⁻¹ j)
    have hp : (fun i => y (σ i)) (σ⁻¹ j) = 1 := by simp [hj]
    have hprod : (List.ofFn fun i => y ((σ * Equiv.swap (σ⁻¹ j) (nb hr (σ⁻¹ j))) i)) =
        List.ofFn ((fun i => y (σ i)) ∘ Equiv.swap (σ⁻¹ j) (nb hr (σ⁻¹ j))) := rfl
    have hsign : ((Equiv.Perm.sign (σ * Equiv.swap (σ⁻¹ j) (nb hr (σ⁻¹ j))) : ℤˣ) : ℤ) =
        - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne.symm]
      simp
    rw [hprod, adj2 (fun i => y (σ i)) (σ⁻¹ j) (nb hr (σ⁻¹ j)) (nb_adj hr _) hp, hsign, neg_smul,
      add_neg_cancel]
  · intro σ _ e
    have : Equiv.swap (σ⁻¹ j) (nb hr (σ⁻¹ j)) = 1 := by
      have := congrArg (fun τ => σ⁻¹ * τ) e
      simpa using this
    have h2 := congrArg (fun τ : Equiv.Perm (Fin r) => τ (σ⁻¹ j)) this
    simp at h2
    exact nb_ne hr _ h2
  · intro σ
    have hinv : (σ * Equiv.swap (σ⁻¹ j) (nb hr (σ⁻¹ j)))⁻¹ j = nb hr (σ⁻¹ j) := by
      simp [Equiv.Perm.mul_def, Equiv.swap_inv]
    show (σ * Equiv.swap (σ⁻¹ j) (nb hr (σ⁻¹ j))) *
      Equiv.swap ((σ * Equiv.swap (σ⁻¹ j) (nb hr (σ⁻¹ j)))⁻¹ j)
        (nb hr ((σ * Equiv.swap (σ⁻¹ j) (nb hr (σ⁻¹ j)))⁻¹ j)) = σ
    rw [hinv, nb_nb, mul_assoc, Equiv.swap_comm (nb hr (σ⁻¹ j)) (σ⁻¹ j), Equiv.swap_mul_self,
      mul_one]


noncomputable def Smk (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A] (r : ℕ) :
    MultilinearMap k (fun _ : Fin r => A) A :=
  ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
    ((MultilinearMap.mkPiAlgebraFin k r A).domDomCongr σ)

lemma Smk_apply (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A] (r : ℕ)
    (x : Fin r → A) : Smk k A r x = stdPoly x := by
  simp [Smk, stdPoly, MultilinearMap.sum_apply, MultilinearMap.mkPiAlgebraFin_apply]

theorem main_aux : ∀ (k : Type) [Field k] (n r : ℕ), Even r →
    ∀ (A : Fin r → Matrix (Fin n) (Fin n) k) (α : Fin r → k),
      stdPoly (fun i => A i + α i • (1 : Matrix (Fin n) (Fin n) k)) = stdPoly A := by
  intro k _ n r hr A α
  classical
  have ha : ∀ s : Finset (Fin r),
      stdPoly (fun i => A i + (if i ∈ s then α i • (1 : Matrix (Fin n) (Fin n) k) else 0)) =
        stdPoly A := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      set y : Fin r → Matrix (Fin n) (Fin n) k :=
        fun i => A i + (if i ∈ s then α i • (1 : Matrix (Fin n) (Fin n) k) else 0) with hy
      have hyj : y j = A j := by simp [hy, hj]
      have e : (fun i => A i + (if i ∈ insert j s then α i • (1 : Matrix (Fin n) (Fin n) k)
          else 0)) = Function.update y j (y j + α j • 1) := by
        ext i : 1
        by_cases hij : i = j
        · subst hij; simp [hyj]
        · simp [hy, hij, Function.update_of_ne]
      rw [e, ← Smk_apply k _ r, MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
        Function.update_eq_self, Smk_apply, Smk_apply, key hr (Function.update y j 1) j (by simp),
        smul_zero, add_zero]
      exact ih
  have := ha Finset.univ
  simpa using this

end OMA.Sol44799

theorem OMA.solution : type_of% @OMA.S_mo_44799.main := OMA.Sol44799.main_aux
