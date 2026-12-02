import OMAStatements.S_arxiv_2207_08322
import Mathlib

namespace OMA.S_arxiv_2207_08322

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1
  ext x
  by_cases hx : p x <;> simp [hx]

private lemma card_mul_ne (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : F) :
    (Finset.univ.filter (fun p : F × F => p.1 * p.2 ≠ k)).card =
      if k = 0 then (Fintype.card F - 1) ^ 2
      else Fintype.card F ^ 2 - (Fintype.card F - 1) := by
  set n := Fintype.card F
  have hcomp :
      (Finset.univ.filter (fun p : F × F => p.1 * p.2 ≠ k)).card +
        (Finset.univ.filter (fun p : F × F => p.1 * p.2 = k)).card = n ^ 2 := by
    have h := card_filter_add_not (Finset.univ : Finset (F × F)) (fun p : F × F => p.1 * p.2 = k)
    simp only [Finset.card_univ, Fintype.card_prod, ← sq] at h
    rw [add_comm]
    simpa [n] using h
  have hn1 : 1 ≤ n := Fintype.card_pos
  split_ifs with hk
  · subst hk
    have hmul0 : Finset.univ.filter (fun p : F × F => p.1 * p.2 ≠ 0) =
        (Finset.univ.erase (0 : F)) ×ˢ (Finset.univ.erase (0 : F)) := by
      ext ⟨b, c⟩
      simp
    rw [hmul0, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, sq]
  · have heq : Finset.univ.filter (fun p : F × F => p.1 * p.2 = k) =
        (Finset.univ.erase (0 : F)).image (fun b => (b, b⁻¹ * k)) := by
      ext ⟨b, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq]
      constructor
      · intro hbc
        have hb0 : b ≠ 0 := by intro h0; rw [h0, zero_mul] at hbc; exact hk hbc.symm
        refine ⟨b, ⟨hb0, trivial⟩, rfl, ?_⟩
        calc b⁻¹ * k = b⁻¹ * (b * c) := by rw [hbc]
          _ = (b⁻¹ * b) * c := by rw [mul_assoc]
          _ = c := by rw [inv_mul_cancel₀ hb0, one_mul]
      · rintro ⟨b', ⟨hb', _⟩, rfl, rfl⟩
        rw [← mul_assoc, mul_inv_cancel₀ hb', one_mul]
    have hcard_eq : (Finset.univ.filter (fun p : F × F => p.1 * p.2 = k)).card = n - 1 := by
      rw [heq, Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      · intro b1 _ b2 _ h
        exact (Prod.mk.inj h).1
    omega

private lemma card_gl2_trace {ℓ : ℕ} [Fact ℓ.Prime] (t : ZMod ℓ) :
    (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
        Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = t} : ℤ) =
      if t = 0 then (ℓ : ℤ) ^ 3 - (ℓ : ℤ) ^ 2
      else (ℓ : ℤ) ^ 3 - (ℓ : ℤ) ^ 2 - ℓ := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  let e : {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
        Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = t} ≃
      {x : ZMod ℓ × (ZMod ℓ × ZMod ℓ) // x.2.1 * x.2.2 ≠ x.1 * (t - x.1)} :=
    { toFun := fun ⟨M, hM⟩ =>
        ⟨(M.1 0 0, (M.1 0 1, M.1 1 0)), by
          have htr : M.1 0 0 + M.1 1 1 = t := by
            simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hM
          have hd : M.1 1 1 = t - M.1 0 0 := eq_sub_of_add_eq' htr
          have hdet : M.1.det ≠ 0 := Units.ne_zero M.det
          rw [Matrix.det_fin_two, hd] at hdet
          intro hbc
          apply hdet
          rw [hbc, sub_self]⟩
      invFun := fun ⟨⟨a, b, c⟩, hx⟩ =>
        ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, t - a] (by
            rw [Matrix.det_fin_two]
            simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            exact sub_ne_zero.mpr (Ne.symm hx)),
          by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
      left_inv := by
        rintro ⟨M, hM⟩
        apply Subtype.ext
        apply Units.ext
        apply Matrix.ext
        intro i j
        have htr : M.1 0 0 + M.1 1 1 = t := by
          simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hM
        have hd : M.1 1 1 = t - M.1 0 0 := eq_sub_of_add_eq' htr
        change (!![M.1 0 0, M.1 0 1; M.1 1 0, t - M.1 0 0] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) i j = M.1 i j
        fin_cases i <;> fin_cases j <;> simp [hd]
      right_inv := by
        rintro ⟨⟨a, b, c⟩, hx⟩
        apply Subtype.ext
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : (Finset.univ.filter (fun x : ZMod ℓ × (ZMod ℓ × ZMod ℓ) =>
        x.2.1 * x.2.2 ≠ x.1 * (t - x.1))).card =
      ∑ a : ZMod ℓ, (Finset.univ.filter (fun p : ZMod ℓ × ZMod ℓ =>
        p.1 * p.2 ≠ a * (t - a))).card := by
    let emb : ZMod ℓ → (ZMod ℓ × ZMod ℓ) ↪ (ZMod ℓ × (ZMod ℓ × ZMod ℓ)) :=
      fun a => ⟨fun p => (a, p), fun _ _ h => (Prod.mk.inj h).2⟩
    have h1 : Finset.univ.filter (fun x : ZMod ℓ × (ZMod ℓ × ZMod ℓ) =>
          x.2.1 * x.2.2 ≠ x.1 * (t - x.1)) =
        Finset.univ.biUnion (fun a : ZMod ℓ =>
          (Finset.univ.filter (fun p : ZMod ℓ × ZMod ℓ => p.1 * p.2 ≠ a * (t - a))).map (emb a)) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, emb]
      constructor
      · intro h
        exact ⟨a, (b, c), h, rfl⟩
      · rintro ⟨a', ⟨b', c'⟩, h, h2⟩
        obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        exact h
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => Finset.card_map (emb a)
    · intro a1 _ a2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, emb] at hx1 hx2
      obtain ⟨_, _, rfl⟩ := hx1
      obtain ⟨_, _, h2⟩ := hx2
      exact hne (Prod.mk.inj h2).1.symm
  rw [hsum]
  simp_rw [card_mul_ne, ZMod.card]
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  split_ifs with ht
  · subst ht
    have hsplit : (∑ a : ZMod ℓ,
        if a * (0 - a) = 0 then (ℓ - 1) ^ 2 else ℓ ^ 2 - (ℓ - 1)) =
        (ℓ - 1) ^ 2 + (ℓ - 1) * (ℓ ^ 2 - (ℓ - 1)) := by
      have h0 : ∀ a : ZMod ℓ, a * (0 - a) = 0 ↔ a = 0 := by
        intro a; simp
      simp_rw [h0]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hf1 : (Finset.univ.filter (fun a : ZMod ℓ => a = 0)).card = 1 := by
        have : Finset.univ.filter (fun a : ZMod ℓ => a = 0) = {0} := by ext a; simp
        rw [this, Finset.card_singleton]
      have hf2 : (Finset.univ.filter (fun a : ZMod ℓ => ¬ a = 0)).card = ℓ - 1 := by
        have : Finset.univ.filter (fun a : ZMod ℓ => ¬ a = 0) = Finset.univ.erase (0 : ZMod ℓ) := by
          ext a; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      rw [hf1, hf2, one_mul]
    rw [hsplit]
    have hle1 : ℓ - 1 ≤ ℓ ^ 2 := by
      have : ℓ ≤ ℓ ^ 2 := by nlinarith
      omega
    push_cast [Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_sub hle1]
    ring
  · have hsplit : (∑ a : ZMod ℓ,
        if a * (t - a) = 0 then (ℓ - 1) ^ 2 else ℓ ^ 2 - (ℓ - 1)) =
        2 * (ℓ - 1) ^ 2 + (ℓ - 2) * (ℓ ^ 2 - (ℓ - 1)) := by
      have h0 : ∀ a : ZMod ℓ, a * (t - a) = 0 ↔ a = 0 ∨ a = t := by
        intro a; simp [sub_eq_zero, eq_comm]
      simp_rw [h0]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hf1 : (Finset.univ.filter (fun a : ZMod ℓ => a = 0 ∨ a = t)).card = 2 := by
        have : Finset.univ.filter (fun a : ZMod ℓ => a = 0 ∨ a = t) = {0, t} := by
          ext a; simp
        rw [this, Finset.card_pair (Ne.symm ht)]
      have hf2 : (Finset.univ.filter (fun a : ZMod ℓ => ¬ (a = 0 ∨ a = t))).card = ℓ - 2 := by
        have hcomp := card_filter_add_not (Finset.univ : Finset (ZMod ℓ))
          (fun a : ZMod ℓ => a = 0 ∨ a = t)
        rw [hf1, Finset.card_univ, ZMod.card] at hcomp
        omega
      rw [hf1, hf2]
    rw [hsplit]
    have hle1 : ℓ - 1 ≤ ℓ ^ 2 := by
      have : ℓ ≤ ℓ ^ 2 := by nlinarith
      omega
    push_cast [Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_sub hℓ2, Nat.cast_sub hle1]
    ring

lemma solution_aux : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ∀ α : ℤ,
    (¬ (ℓ : ℤ) ∣ α →
      (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (α : ZMod ℓ)} : ℤ)
        = (ℓ : ℤ) ^ 3 - (ℓ : ℤ) ^ 2 - ℓ) ∧
    ((ℓ : ℤ) ∣ α →
      (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (α : ZMod ℓ)} : ℤ)
        = (ℓ : ℤ) ^ 3 - (ℓ : ℤ) ^ 2) := by
  intro ℓ hℓ _ α
  have : Fact ℓ.Prime := ⟨hℓ⟩
  constructor
  · intro hndvd
    have hne : (α : ZMod ℓ) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [card_gl2_trace, if_neg hne]
  · intro hdvd
    have heq : (α : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ).mpr hdvd
    rw [card_gl2_trace, if_pos heq]

end OMA.S_arxiv_2207_08322

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08322.main := OMA.S_arxiv_2207_08322.solution_aux
