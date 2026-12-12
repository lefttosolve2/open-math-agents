import OMAStatements.S_mo_473909

open OMA.S_mo_473909

namespace OMA.P_mo_473909

/-! ### Part 1: Algebraic splitting of commuting bi-Hermitian spaces -/

private lemma g_Iplus_skew {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (u v : V) : B.g (B.Iplus u) v = -B.g u (B.Iplus v) := by
  have h := B.Iplus_orth (B.Iplus u) v
  rw [B.Iplus_sq, map_neg, LinearMap.neg_apply] at h
  exact h.symm

private lemma g_Iminus_skew {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (u v : V) : B.g (B.Iminus u) v = -B.g u (B.Iminus v) := by
  have h := B.Iminus_orth (B.Iminus u) v
  rw [B.Iminus_sq, map_neg, LinearMap.neg_apply] at h
  exact h.symm

private lemma bihermQ_apply {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (v : V) : bihermQ B v = -B.Iplus (B.Iminus v) := rfl

private lemma bihermQ_sq {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (v : V) : bihermQ B (bihermQ B v) = v := by
  rw [bihermQ_apply, bihermQ_apply, map_neg, map_neg, neg_neg, B.comm, B.Iplus_sq,
      map_neg, B.Iminus_sq, neg_neg]

private lemma bihermQ_symm {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (u v : V) : B.g (bihermQ B u) v = B.g u (bihermQ B v) := by
  rw [bihermQ_apply, bihermQ_apply, map_neg, LinearMap.neg_apply, map_neg,
      g_Iplus_skew, g_Iminus_skew, neg_neg, B.comm]

private lemma bihermQ_comm {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (v : V) :
    bihermQ B (B.Iplus v) = B.Iplus (bihermQ B v) ∧
    bihermQ B (B.Iminus v) = B.Iminus (bihermQ B v) := by
  constructor
  · rw [bihermQ_apply, bihermQ_apply, map_neg, ← B.comm]
  · rw [bihermQ_apply, bihermQ_apply, map_neg, B.comm]

private lemma Iminus_eq_of_Q_eq {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    {v : V} (hv : bihermQ B v = v) : B.Iminus v = B.Iplus v := by
  have h := congrArg B.Iplus hv
  rw [bihermQ_apply, map_neg, B.Iplus_sq, neg_neg] at h
  exact h

private lemma Iminus_eq_of_Q_neg {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    {v : V} (hv : bihermQ B v = -v) : B.Iminus v = -B.Iplus v := by
  have h := congrArg B.Iplus hv
  rw [bihermQ_apply, map_neg, B.Iplus_sq, neg_neg, map_neg] at h
  exact h

private lemma g_eq_zero_of_Q_opp {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    {u v : V} (hu : bihermQ B u = u) (hv : bihermQ B v = -v) : B.g u v = 0 := by
  have h : B.g u v = -B.g u v := by
    calc B.g u v = B.g (bihermQ B u) v := by rw [hu]
      _ = B.g u (bihermQ B v) := bihermQ_symm B u v
      _ = B.g u (-v) := by rw [hv]
      _ = -B.g u v := map_neg (B.g u) v
  linarith

private lemma part1_biherm_splitting
    (V : Type) [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V) :
    (∀ v : V, bihermQ B (bihermQ B v) = v) ∧
    (∀ u v : V, B.g (bihermQ B u) v = B.g u (bihermQ B v)) ∧
    (∀ v : V, bihermQ B (B.Iplus v) = B.Iplus (bihermQ B v) ∧
              bihermQ B (B.Iminus v) = B.Iminus (bihermQ B v)) ∧
    (∀ v : V, ∃ vp vm : V,
      v = vp + vm ∧
      bihermQ B vp = vp ∧ bihermQ B vm = -vm ∧
      B.Iminus vp = B.Iplus vp ∧ B.Iminus vm = -B.Iplus vm ∧
      B.g vp vm = 0) ∧
    (∀ u up um v vp vm : V,
      u = up + um → v = vp + vm →
      bihermQ B up = up → bihermQ B um = -um →
      bihermQ B vp = vp → bihermQ B vm = -vm →
      bihermOmegaPlus B u v = bihermOmegaPlus B up vp + bihermOmegaPlus B um vm ∧
      bihermOmegaMinus B u v = bihermOmegaPlus B up vp - bihermOmegaPlus B um vm) := by
  refine ⟨bihermQ_sq B, bihermQ_symm B, bihermQ_comm B, ?_, ?_⟩
  · intro v
    let vp : V := (1 / 2 : ℝ) • (v + bihermQ B v)
    let vm : V := (1 / 2 : ℝ) • (v - bihermQ B v)
    have hv : v = vp + vm := by
      dsimp only [vp, vm]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]
      norm_num
    have hQp : bihermQ B vp = vp := by
      dsimp only [vp]
      rw [map_smul, map_add, bihermQ_sq, add_comm]
    have hQm : bihermQ B vm = -vm := by
      dsimp only [vm]
      rw [map_smul, map_sub, bihermQ_sq, ← neg_sub, smul_neg]
    exact ⟨vp, vm, hv, hQp, hQm, Iminus_eq_of_Q_eq B hQp, Iminus_eq_of_Q_neg B hQm,
      g_eq_zero_of_Q_opp B hQp hQm⟩
  · intro u up um v vp vm hu hv hQup hQum hQvp hQvm
    have hQIp : bihermQ B (B.Iplus up) = B.Iplus up := by
      rw [(bihermQ_comm B up).1, hQup]
    have hQIm : bihermQ B (B.Iplus um) = -B.Iplus um := by
      rw [(bihermQ_comm B um).1, hQum, map_neg]
    have hcross1 : B.g (B.Iplus up) vm = 0 := g_eq_zero_of_Q_opp B hQIp hQvm
    have hcross2 : B.g (B.Iplus um) vp = 0 := by
      rw [B.g_symm]
      exact g_eq_zero_of_Q_opp B hQvp hQIm
    subst hu; subst hv
    constructor
    · unfold bihermOmegaPlus
      simp only [map_add, LinearMap.add_apply, hcross1, hcross2, add_zero, zero_add]
    · unfold bihermOmegaMinus bihermOmegaPlus
      simp only [map_add, Iminus_eq_of_Q_eq B hQup, Iminus_eq_of_Q_neg B hQum, map_neg,
        LinearMap.add_apply, LinearMap.neg_apply, hcross1, hcross2, neg_zero, add_zero, zero_add,
        sub_eq_add_neg]

/-! ### Part 2: Robert Bryant's 4D local normal form, equal Lee forms, and GK PDE -/

private lemma sum_fin4 {K : Type*} [AddCommMonoid K] (f : Fin 4 → K) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 2, 3} : Finset (Fin 4)))]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]
  · intro i _ hi
    fin_cases i <;> simp at hi

private lemma sum_fin16_pair3_12 (f : Fin 16 → ℝ)
    (h0 : ∀ b : Fin 16, b.val ≠ 3 → b.val ≠ 12 → f b = 0) :
    (∑ b : Fin 16, f b) = f ⟨3, by omega⟩ + f ⟨12, by omega⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨3, by omega⟩, ⟨12, by omega⟩} : Finset (Fin 16)))]
  · rw [Finset.sum_pair (by decide)]
  · intro b _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h0 b (fun h => hb.1 (Fin.ext h)) (fun h => hb.2 (Fin.ext h))

private lemma sum_fin16_oneform (f : Fin 16 → ℝ)
    (h0 : ∀ a : Fin 16, a.val ≠ 1 → a.val ≠ 2 → a.val ≠ 4 → a.val ≠ 8 → f a = 0) :
    (∑ a : Fin 16, f a) =
      f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨4, by omega⟩ + f ⟨8, by omega⟩ := by
  let S : Finset (Fin 16) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨8, by omega⟩}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]
  · intro a _ ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact h0 a (fun h => ha.1 (Fin.ext h)) (fun h => ha.2.1 (Fin.ext h))
      (fun h => ha.2.2.1 (Fin.ext h)) (fun h => ha.2.2.2 (Fin.ext h))

private lemma sum_fin16_threeform (f : Fin 16 → ℝ)
    (h0 : ∀ b : Fin 16, b.val ≠ 7 → b.val ≠ 11 → b.val ≠ 13 → b.val ≠ 14 → f b = 0) :
    (∑ b : Fin 16, f b) =
      f ⟨7, by omega⟩ + f ⟨11, by omega⟩ + f ⟨13, by omega⟩ + f ⟨14, by omega⟩ := by
  let S : Finset (Fin 16) := {⟨7, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]
  · intro b _ hb
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h0 b (fun h => hb.1 (Fin.ext h)) (fun h => hb.2.1 (Fin.ext h))
      (fun h => hb.2.2.1 (Fin.ext h)) (fun h => hb.2.2.2 (Fin.ext h))

private lemma wedge4_basis_left (k : Fin 16) (v : Fin 16 → ℝ) (m : Fin 16) :
    wedge4 (basis4 k) v m =
      ∑ b : Fin 16, if (k.val ||| b.val) = m.val then (wedgeSign4 k b : ℝ) * v b else 0 := by
  unfold wedge4
  rw [Finset.sum_eq_single k]
  · apply Finset.sum_congr rfl
    intro b _
    simp [basis4]
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [basis4, ha]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma wedge4_oneform_bryantOmega {α : Fin 16 → ℝ} (hα : IsOneForm4 α)
    (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (m : Fin 16) :
    wedge4 α (bryantOmega s f1 f2 x) m =
      if m.val = 7 then α ⟨4, by omega⟩ * f1 x
      else if m.val = 11 then α ⟨8, by omega⟩ * f1 x
      else if m.val = 13 then α ⟨1, by omega⟩ * (s * f2 x)
      else if m.val = 14 then α ⟨2, by omega⟩ * (s * f2 x)
      else 0 := by
  unfold wedge4
  rw [sum_fin16_oneform]
  · have hpair : ∀ a : Fin 16,
        (∑ b : Fin 16, if (a.val ||| b.val) = m.val then
          (wedgeSign4 a b : ℝ) * α a * bryantOmega s f1 f2 x b else 0) =
        (if (a.val ||| 3) = m.val then (wedgeSign4 a ⟨3, by omega⟩ : ℝ) * α a * f1 x else 0) +
        (if (a.val ||| 12) = m.val then
          (wedgeSign4 a ⟨12, by omega⟩ : ℝ) * α a * (s * f2 x) else 0) := by
      intro a
      rw [sum_fin16_pair3_12]
      · simp [bryantOmega]
      · intro b h3 h12
        simp [bryantOmega, h3, h12]
    rw [hpair, hpair, hpair, hpair]
    fin_cases m <;> simp [wedgeSign4]
  · intro a h1 h2 h4 h8
    apply Finset.sum_eq_zero
    intro b _
    simp [hα a h1 h2 h4 h8]

private lemma pd_zero (i : Fin 4) (x : Fin 4 → ℝ) :
    pd i (fun _ => (0 : ℝ)) x = 0 := by
  unfold pd
  exact deriv_const (x i) (0 : ℝ)

private lemma pd_neg (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    pd i (fun y => -f y) x = -pd i f x := by
  unfold pd
  exact deriv.neg

private lemma pd_bryantOmega_mul (i : Fin 4) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    pd i (fun y => s * f y) x = s * pd i f x := by
  rcases hs with rfl | rfl
  · simp [pd]
  · simp only [neg_one_mul]
    exact pd_neg i f x

private lemma extD4_bryantOmega (s : ℝ) (hs : s = 1 ∨ s = -1)
    (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (m : Fin 16) :
    extD4 (bryantOmega s f1 f2) x m =
      if m.val = 7 then pd 2 f1 x
      else if m.val = 11 then pd 3 f1 x
      else if m.val = 13 then s * pd 0 f2 x
      else if m.val = 14 then s * pd 1 f2 x
      else 0 := by
  unfold extD4
  simp_rw [wedge4_basis_left]
  have hterm : ∀ i : Fin 4,
      (∑ b : Fin 16, if ((bit4 i).val ||| b.val) = m.val then
        (wedgeSign4 (bit4 i) b : ℝ) * pd i (fun y => bryantOmega s f1 f2 y b) x else 0) =
      (if ((bit4 i).val ||| 3) = m.val then
        (wedgeSign4 (bit4 i) ⟨3, by omega⟩ : ℝ) * pd i f1 x else 0) +
      (if ((bit4 i).val ||| 12) = m.val then
        (wedgeSign4 (bit4 i) ⟨12, by omega⟩ : ℝ) * (s * pd i f2 x) else 0) := by
    intro i
    rw [sum_fin16_pair3_12]
    · simp only [bryantOmega, ite_true, show (12 : ℕ) ≠ 3 by omega, ite_false]
      rw [pd_bryantOmega_mul i s hs f2 x]
    · intro b h3 h12
      simp only [bryantOmega, h3, h12, ite_false]
      rw [pd_zero, mul_zero, ite_self]
  simp_rw [hterm]
  rw [sum_fin4]
  fin_cases m <;> simp [bit4, wedgeSign4]

private lemma bismutH_explicit (s : ℝ) (hs : s = 1 ∨ s = -1)
    (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (m : Fin 16) :
    bismutH s f1 f2 x m =
      if m.val = 7 then -s * pd 3 f1 x
      else if m.val = 11 then s * pd 2 f1 x
      else if m.val = 13 then -s * pd 1 f2 x
      else if m.val = 14 then s * pd 0 f2 x
      else 0 := by
  unfold bismutH
  fin_cases m <;> simp [pullbackI, extD4_bryantOmega s hs f1 f2 x]

private lemma extD4_bismutH_one (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (m : Fin 16) :
    extD4 (bismutH 1 f1 f2) x m =
      if m.val = 15 then
        pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x
      else 0 := by
  unfold extD4
  simp_rw [wedge4_basis_left]
  have hB : ∀ y k, bismutH 1 f1 f2 y k =
      if k.val = 7 then -pd 3 f1 y
      else if k.val = 11 then pd 2 f1 y
      else if k.val = 13 then -pd 1 f2 y
      else if k.val = 14 then pd 0 f2 y
      else 0 := by
    intro y k
    rw [bismutH_explicit 1 (Or.inl rfl) f1 f2 y k]
    simp
  have hterm : ∀ i : Fin 4,
      (∑ b : Fin 16, if ((bit4 i).val ||| b.val) = m.val then
        (wedgeSign4 (bit4 i) b : ℝ) * pd i (fun y => bismutH 1 f1 f2 y b) x else 0) =
      (if ((bit4 i).val ||| 7) = m.val then
        (wedgeSign4 (bit4 i) ⟨7, by omega⟩ : ℝ) * (-pd i (pd 3 f1) x) else 0) +
      (if ((bit4 i).val ||| 11) = m.val then
        (wedgeSign4 (bit4 i) ⟨11, by omega⟩ : ℝ) * pd i (pd 2 f1) x else 0) +
      (if ((bit4 i).val ||| 13) = m.val then
        (wedgeSign4 (bit4 i) ⟨13, by omega⟩ : ℝ) * (-pd i (pd 1 f2) x) else 0) +
      (if ((bit4 i).val ||| 14) = m.val then
        (wedgeSign4 (bit4 i) ⟨14, by omega⟩ : ℝ) * pd i (pd 0 f2) x else 0) := by
    intro i
    rw [sum_fin16_threeform]
    · simp only [hB, ite_true,
        show (11 : ℕ) ≠ 7 by omega, show (13 : ℕ) ≠ 7 by omega, show (13 : ℕ) ≠ 11 by omega,
        show (14 : ℕ) ≠ 7 by omega, show (14 : ℕ) ≠ 11 by omega, show (14 : ℕ) ≠ 13 by omega,
        ite_false]
      rw [pd_neg i (pd 3 f1) x, pd_neg i (pd 1 f2) x]
    · intro b h7 h11 h13 h14
      simp only [hB, h7, h11, h13, h14, ite_false]
      rw [pd_zero, mul_zero, ite_self]
  simp_rw [hterm]
  rw [sum_fin4]
  fin_cases m <;> simp [bit4, wedgeSign4]
  ring

private lemma part2_bryant_4d (f1 f2 : (Fin 4 → ℝ) → ℝ)
    (hpos : ∀ x : Fin 4 → ℝ, 0 < f1 x ∧ 0 < f2 x) :
    (∀ x : Fin 4 → ℝ, IsOneForm4 (bryantLeeForm f1 f2 x)) ∧
    (∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ (x : Fin 4 → ℝ) (α : Fin 16 → ℝ),
      IsOneForm4 α →
      (wedge4 α (bryantOmega s f1 f2 x) = extD4 (bryantOmega s f1 f2) x ↔
        α = bryantLeeForm f1 f2 x)) ∧
    (∀ x : Fin 4 → ℝ, bismutH 1 f1 f2 x + bismutH (-1) f1 f2 x = 0) ∧
    (∀ x : Fin 4 → ℝ,
      extD4 (bismutH 1 f1 f2) x =
        (fun m => if m.val = 15 then
          pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x
        else 0) ∧
      (extD4 (bismutH 1 f1 f2) x = 0 ↔
        pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x m h1 h2 h4 h8
    simp [bryantLeeForm, h1, h2, h4, h8]
  · intro s hs x α hα
    have hf1 : f1 x ≠ 0 := ne_of_gt (hpos x).1
    have hf2 : f2 x ≠ 0 := ne_of_gt (hpos x).2
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    constructor
    · intro heq
      ext m
      have h7 := congrArg (fun u : Fin 16 → ℝ => u ⟨7, by omega⟩) heq
      have h11 := congrArg (fun u : Fin 16 → ℝ => u ⟨11, by omega⟩) heq
      have h13 := congrArg (fun u : Fin 16 → ℝ => u ⟨13, by omega⟩) heq
      have h14 := congrArg (fun u : Fin 16 → ℝ => u ⟨14, by omega⟩) heq
      rw [wedge4_oneform_bryantOmega hα s f1 f2 x, extD4_bryantOmega s hs f1 f2 x] at h7 h11 h13 h14
      simp only [ite_true, show (11 : ℕ) ≠ 7 by omega, show (13 : ℕ) ≠ 7 by omega,
        show (13 : ℕ) ≠ 11 by omega, show (14 : ℕ) ≠ 7 by omega,
        show (14 : ℕ) ≠ 11 by omega, show (14 : ℕ) ≠ 13 by omega, ite_false] at h7 h11 h13 h14
      fin_cases m
      · exact hα ⟨0, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · simp only [bryantLeeForm, ite_true]
        exact (eq_div_iff hf2).mpr (mul_left_cancel₀ hs0 (by linarith))
      · simp only [bryantLeeForm, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true]
        exact (eq_div_iff hf2).mpr (mul_left_cancel₀ hs0 (by linarith))
      · exact hα ⟨3, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · simp only [bryantLeeForm, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
          ite_false, ite_true]
        exact (eq_div_iff hf1).mpr h7
      · exact hα ⟨5, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · exact hα ⟨6, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · exact hα ⟨7, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · simp only [bryantLeeForm, show (8 : ℕ) ≠ 1 by omega, show (8 : ℕ) ≠ 2 by omega,
          show (8 : ℕ) ≠ 4 by omega, ite_false, ite_true]
        exact (eq_div_iff hf1).mpr h11
      · exact hα ⟨9, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · exact hα ⟨10, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · exact hα ⟨11, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · exact hα ⟨12, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · exact hα ⟨13, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · exact hα ⟨14, by omega⟩ (by decide) (by decide) (by decide) (by decide)
      · exact hα ⟨15, by omega⟩ (by decide) (by decide) (by decide) (by decide)
    · rintro rfl
      ext m
      rw [wedge4_oneform_bryantOmega hα s f1 f2 x, extD4_bryantOmega s hs f1 f2 x]
      fin_cases m <;> simp [bryantLeeForm, div_mul_cancel₀ _ hf1]
      · rw [← mul_assoc, mul_comm _ s, mul_assoc, div_mul_cancel₀ _ hf2]
      · rw [← mul_assoc, mul_comm _ s, mul_assoc, div_mul_cancel₀ _ hf2]
  · intro x
    ext m
    change bismutH 1 f1 f2 x m + bismutH (-1) f1 f2 x m = 0
    rw [bismutH_explicit 1 (Or.inl rfl) f1 f2 x m,
        bismutH_explicit (-1) (Or.inr rfl) f1 f2 x m]
    fin_cases m <;> simp
  · intro x
    have hD : extD4 (bismutH 1 f1 f2) x =
        fun m => if m.val = 15 then
          pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x
        else 0 := by
      ext m
      exact extD4_bismutH_one f1 f2 x m
    refine ⟨hD, ?_⟩
    rw [hD]
    constructor
    · intro h0
      have h15 := congrArg (fun u : Fin 16 → ℝ => u ⟨15, by omega⟩) h0
      simpa using h15
    · intro h0
      ext m
      simp [h0]

/-! ### Part 3: Compact T^4 commuting bi-Hermitian example with θ_+ = θ_- ≠ 0, dH_+ ≠ 0 -/

private lemma pd_torusF1_two (x : Fin 4 → ℝ) :
    pd 2 torusF1 x = -Real.sin (x 2) := by
  unfold pd torusF1
  have hfun : (fun t : ℝ => 2 + Real.cos (Function.update x 2 t 2)) =
      (fun t : ℝ => 2 + Real.cos t) := by
    ext t
    simp
  rw [hfun]
  exact ((Real.hasDerivAt_cos (x 2)).const_add (2 : ℝ)).deriv

private lemma pd_pd_torusF1_two (x : Fin 4 → ℝ) :
    pd 2 (pd 2 torusF1) x = -Real.cos (x 2) := by
  change deriv (fun t : ℝ => pd 2 torusF1 (Function.update x 2 t)) (x 2) = -Real.cos (x 2)
  have hfun : (fun t : ℝ => pd 2 torusF1 (Function.update x 2 t)) =
      (fun t : ℝ => -Real.sin t) := by
    ext t
    rw [pd_torusF1_two]
    simp
  rw [hfun]
  exact ((Real.hasDerivAt_sin (x 2)).neg).deriv

private lemma pd_torusF1_three (x : Fin 4 → ℝ) :
    pd 3 torusF1 x = 0 := by
  unfold pd torusF1
  have hfun : (fun t : ℝ => 2 + Real.cos (Function.update x 3 t 2)) =
      (fun _ : ℝ => 2 + Real.cos (x 2)) := by
    ext t
    simp
  rw [hfun]
  exact deriv_const (x 3) _

private lemma pd_torusF2 (i : Fin 4) (x : Fin 4 → ℝ) :
    pd i torusF2 x = 0 := by
  unfold pd torusF2
  exact deriv_const (x i) (1 : ℝ)

private lemma part3_compact_torus_example :
    (∀ x : Fin 4 → ℝ, 0 < torusF1 x ∧ 0 < torusF2 x) ∧
    (∀ (x : Fin 4 → ℝ) (k : Fin 4 → ℤ),
      torusF1 (fun i => x i + (k i : ℝ) * (2 * Real.pi)) = torusF1 x ∧
      torusF2 (fun i => x i + (k i : ℝ) * (2 * Real.pi)) = torusF2 x) ∧
    (∃ x : Fin 4 → ℝ, bryantLeeForm torusF1 torusF2 x ≠ 0) ∧
    (∃ x : Fin 4 → ℝ, extD4 (bismutH 1 torusF1 torusF2) x ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, by simp [torusF2]⟩
    unfold torusF1
    linarith [Real.neg_one_le_cos (x 2)]
  · intro x k
    refine ⟨?_, rfl⟩
    unfold torusF1
    rw [Real.cos_add_int_mul_two_pi]
  · refine ⟨fun _ => Real.pi / 2, ?_⟩
    intro h0
    have h4 := congrArg (fun u : Fin 16 → ℝ => u ⟨4, by omega⟩) h0
    simp only [bryantLeeForm, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
      ite_false, ite_true, pd_torusF1_two, torusF1, Real.sin_pi_div_two, Real.cos_pi_div_two] at h4
    norm_num at h4
  · refine ⟨fun _ => 0, ?_⟩
    intro h0
    have h15 := congrArg (fun u : Fin 16 → ℝ => u ⟨15, by omega⟩) h0
    rw [extD4_bismutH_one] at h15
    have h33 : pd 3 (pd 3 torusF1) (fun _ => 0) = 0 := by
      have hfn : pd 3 torusF1 = fun _ => 0 := funext pd_torusF1_three
      rw [hfn]
      exact pd_zero 3 _
    have h00 : pd 0 (pd 0 torusF2) (fun _ => 0) = 0 := by
      have hfn : pd 0 torusF2 = fun _ => 0 := funext (pd_torusF2 0)
      rw [hfn]
      exact pd_zero 0 _
    have h11 : pd 1 (pd 1 torusF2) (fun _ => 0) = 0 := by
      have hfn : pd 1 torusF2 = fun _ => 0 := funext (pd_torusF2 1)
      rw [hfn]
      exact pd_zero 1 _
    simp only [ite_true, pd_pd_torusF1_two, h33, h00, h11, Real.cos_zero] at h15
    norm_num at h15

end OMA.P_mo_473909

theorem OMA.solution : type_of% @OMA.S_mo_473909.main := by
  exact ⟨OMA.P_mo_473909.part1_biherm_splitting,
         OMA.P_mo_473909.part2_bryant_4d,
         OMA.P_mo_473909.part3_compact_torus_example⟩
