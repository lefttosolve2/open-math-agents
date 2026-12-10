import OMAStatements.S_mo_270853
import Mathlib

open OMA.S_mo_270853 in
theorem OMA.aux_key_mo_270853 {m n : ℕ} (hmn : m < n) (v : Fin m → ℂ) (b : Fin m → ℂ)
    (hb : ∀ i j, v i = v j → b i = b j) (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ ∃ i, v i = z)
    (i : Fin m) :
    ∑ j : Fin (n + 1), v i ^ j.val * (Lagrange.interpolate s id (nodeValue v b)).coeff j.val
      = b i := by
  set P := Lagrange.interpolate s id (nodeValue v b) with hP
  have hinj : Set.InjOn (id : ℂ → ℂ) (s : Set ℂ) := Set.injOn_id _
  have hcard : s.card ≤ m := by
    classical
    have hsub : s ⊆ Finset.univ.image v := by
      intro z hz
      obtain ⟨k, hk⟩ := (hs z).1 hz
      exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
    calc s.card ≤ (Finset.univ.image v).card := Finset.card_le_card hsub
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = m := by simp
  have hdeg : P.natDegree < n + 1 := by
    by_cases hP0 : P = 0
    · rw [hP0]; simp
    · rw [Polynomial.natDegree_lt_iff_degree_lt hP0]
      calc P.degree < s.card := Lagrange.degree_interpolate_lt _ hinj
        _ ≤ ((n + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : s.card ≤ n + 1)
  have hsum : ∑ j : Fin (n + 1), v i ^ j.val * P.coeff j.val = P.eval (v i) := by
    rw [Polynomial.eval_eq_sum_range' hdeg, Fin.sum_univ_eq_sum_range
      (fun j => v i ^ j * P.coeff j)]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  have hvi : v i ∈ s := (hs (v i)).2 ⟨i, rfl⟩
  have := Lagrange.eval_interpolate_at_node (nodeValue v b) hinj hvi
  simp only [id] at this
  rw [hP, this]
  unfold nodeValue
  have hex : ∃ k, v k = v i := ⟨i, rfl⟩
  rw [dif_pos hex]
  exact hb _ _ hex.choose_spec

open OMA.S_mo_270853 in
theorem OMA.solution : type_of% @OMA.S_mo_270853.main := by
  intro m n a b hmn _
  intro v
  constructor
  · rintro ⟨x, hx⟩
    have hb : ∀ i j, v i = v j → b i = b j := by
      intro i j hij
      rw [← hx i, ← hx j, hij]
    exact ⟨hb, fun s hs i => OMA.aux_key_mo_270853 hmn v b hb s hs i⟩
  · rintro ⟨hb, hall⟩
    classical
    let s : Finset ℂ := Finset.univ.image v
    have hs : ∀ z, z ∈ s ↔ ∃ i, v i = z := by
      intro z
      simp [s]
    exact ⟨fun j => (Lagrange.interpolate s id (nodeValue v b)).coeff j.val,
      fun i => hall s hs i⟩
