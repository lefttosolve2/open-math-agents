import OMAStatements.S_mo_20626

-- Problem: MathOverflow 20626
-- Credit: @kent234535
--
-- Disproof of the conjectured identity α_{I,n}(t) = ∑_{w ∈ S_n^B, D_R(w) ⊆ I} (-1)^{l(w)} t^{\tilde{L}(w)}
-- at n = 1, I = {0}.
-- Here S_1^B = {1, s_0} with l(1) = 0, l(s_0) = 1, and \tilde{L}(1) = \tilde{L}(s_0) = 0
-- (since the only elements of [±1] are -1 and 1, which are congruent mod 2).
-- Both 1 and s_0 satisfy D_R(w) ⊆ {0}, so the RHS sum is 1 + (-1) = 0,
-- while α_{{0},1}(t) = (1 - t) / 1 = 1 - t ≠ 0.

open OMA.S_mo_20626
open scoped BigOperators

private lemma signedIdx1_cases (x : SignedIdx 1) : x.1 = 1 ∨ x.1 = -1 := by
  have hx := x.2
  simp only [Finset.mem_erase, Finset.mem_Icc] at hx
  omega

private lemma signedPerm1_cases (w : SignedPerm 1) : w = 1 ∨ w = gen 1 0 := by
  let p : SignedIdx 1 := ⟨1, by simp⟩
  have hp : (w.1 p).1 = 1 ∨ (w.1 p).1 = -1 := signedIdx1_cases (w.1 p)
  rcases hp with h1 | h1
  · left
    ext x
    rcases signedIdx1_cases x with hx | hx
    · have hxp : x = p := by ext; exact hx
      rw [hxp, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq, h1]
    · have hxnp : x = negIdx p := by ext; simp [negIdx, p, hx]
      rw [hxnp, w.2 p, h1]
      simp [negIdx, p]
  · right
    ext x
    rcases signedIdx1_cases x with hx | hx
    · have hxp : x = p := by ext; exact hx
      rw [hxp, h1]
      change _ = ((gen 1 0).1 p).1
      simp [gen, genFun, genFunVal, p]
    · have hxnp : x = negIdx p := by ext; simp [negIdx, p, hx]
      rw [hxnp, w.2 p, h1]
      change -(-1 : ℤ) = ((gen 1 0).1 (negIdx p)).1
      simp [gen, genFun, genFunVal, negIdx, p]

private lemma one_ne_gen10 : (1 : SignedPerm 1) ≠ gen 1 0 := by
  intro h
  let p : SignedIdx 1 := ⟨1, by simp⟩
  have h1 := congrArg (fun w : SignedPerm 1 => (w.1 p).1) h
  change (1 : ℤ) = ((gen 1 0).1 p).1 at h1
  simp [gen, genFun, genFunVal, p] at h1

private lemma coxeterLength_1_one : coxeterLength 1 1 = 0 := by
  unfold coxeterLength
  apply Nat.sInf_eq_zero.mpr
  left
  exact ⟨[], rfl, rfl⟩

private lemma coxeterLength_1_gen0 : coxeterLength 1 (gen 1 0) = 1 := by
  unfold coxeterLength
  have hmem : 1 ∈ { k : ℕ | ∃ ws : List (Fin 1), ws.length = k ∧ (ws.map (gen 1)).prod = gen 1 0 } :=
    ⟨[0], rfl, by simp⟩
  have hle : sInf { k : ℕ | ∃ ws : List (Fin 1), ws.length = k ∧ (ws.map (gen 1)).prod = gen 1 0 } ≤ 1 :=
    Nat.sInf_le hmem
  have hne0 : sInf { k : ℕ | ∃ ws : List (Fin 1), ws.length = k ∧ (ws.map (gen 1)).prod = gen 1 0 } ≠ 0 := by
    intro h0
    rcases (Nat.sInf_eq_zero.mp h0) with h | h
    · rcases h with ⟨ws, hlen, hprod⟩
      rw [List.length_eq_zero_iff] at hlen
      subst hlen
      simp only [List.map_nil, List.prod_nil] at hprod
      exact one_ne_gen10 hprod
    · have : (1 : ℕ) ∈ (∅ : Set ℕ) := h ▸ hmem
      exact this
  omega

private lemma Ltilde_1_zero (w : SignedPerm 1) : Ltilde 1 w = 0 := by
  unfold Ltilde
  have hempty : (Finset.univ : Finset (SignedIdx 1 × SignedIdx 1)).filter (fun xy =>
      xy.1.1 < xy.2.1 ∧ (w.1 xy.2).1 < (w.1 xy.1).1 ∧ xy.1.1 % 2 ≠ xy.2.1 % 2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro xy _
    rintro ⟨_, _, hmod⟩
    rcases signedIdx1_cases xy.1 with h1 | h1 <;> rcases signedIdx1_cases xy.2 with h2 | h2 <;>
      omega
  rw [hempty, Finset.card_empty]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_20626.main) := by
  intro hmain
  have h1 := hmain 1 (by omega) ({0} : Finset (Fin 1)) ⟨0, Finset.mem_singleton_self 0⟩
  let _ : Fintype (SignedPerm 1) := Fintype.ofFinite (SignedPerm 1)
  let _ : DecidablePred (fun w : SignedPerm 1 =>
    ∀ i : Fin 1, coxeterLength 1 (w * gen 1 i) < coxeterLength 1 w →
      i ∈ ({0} : Finset (Fin 1))) := Classical.decPred _
  have heval := congrArg (Polynomial.eval (2 : ℤ)) h1
  have hlhs : Polynomial.eval (2 : ℤ) (ufact 1) = -1 := by
    simp [ufact, uline]
  have hden : Polynomial.eval (2 : ℤ) (alphaDenom 1 ({0} : Finset (Fin 1))) = 1 := by
    have hsort : (({0} : Finset (Fin 1)).image Fin.val).sort (· ≤ ·) = [0] := by
      simp [Finset.image_singleton]
    simp only [alphaDenom, hsort, ufact, uline,
      List.nil_append, List.zip_cons_cons, List.zip_nil_left,
      List.foldl_cons, List.foldl_nil, Nat.sub_zero]
    norm_num
  have huniv :
      (Finset.univ.filter (fun w : SignedPerm 1 =>
        ∀ i : Fin 1, coxeterLength 1 (w * gen 1 i) < coxeterLength 1 w →
          i ∈ ({0} : Finset (Fin 1)))) = {1, gen 1 0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro _
      exact signedPerm1_cases w
    · intro _ i _
      fin_cases i
      rfl
  rw [Polynomial.eval_mul, hlhs, hden, one_mul, huniv] at heval
  rw [Finset.sum_pair one_ne_gen10] at heval
  simp only [coxeterLength_1_one, coxeterLength_1_gen0, Ltilde_1_zero,
    pow_zero, pow_one, one_smul, neg_smul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_one] at heval
  omega
