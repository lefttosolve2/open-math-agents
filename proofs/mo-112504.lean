import OMAStatements.S_mo_112504

namespace OMA.P_mo_112504

open OMA.S_mo_112504

/-! ### Part 1: Picard lattice identities and intersection numbers on `P̃` -/

private lemma picard_identities :
    (∀ i : Fin 14, classK_Ptilde i + classB i = 2 * classC' i + 3 * classH' i + classE i) ∧
    (∀ i : Fin 14, classK_Ptilde i + classB i - 2 * classH' i = classL i) ∧
    (∀ i : Fin 14, classL i = classP i + classC' i) ∧
    (∀ i : Fin 14, classP i = classC' i + classH i) ∧
    intPair classC' classC' = -3 ∧
    intPair classD classC' = 0 ∧
    intPair classP classC' = 0 ∧
    intPair classP classE = 0 ∧
    intPair classL classC' = -3 ∧
    intPair classD classD = 3 ∧
    intPair classP classP = 4 ∧
    intPair classL classL = 1 ∧
    (∀ m k : ℕ, k < m →
      intPair (fun i => (m : ℤ) * classL i - (k : ℤ) * classC' i) classC' =
        -3 * ((m : ℤ) - (k : ℤ))) := by
  refine ⟨by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [intPair, Fin.sum_univ_succ, classC']
  · simp [intPair, Fin.sum_univ_succ, classD, classC', classH', classH, classE]
  · simp [intPair, Fin.sum_univ_succ, classP, classD, classC', classH', classH, classE]
  · simp [intPair, Fin.sum_univ_succ, classP, classD, classC', classH', classH, classE]
  · simp [intPair, Fin.sum_univ_succ, classL, classC', classH', classH, classE]
  · simp [intPair, Fin.sum_univ_succ, classD, classC', classH', classH, classE]
  · simp [intPair, Fin.sum_univ_succ, classP, classD, classC', classH', classH, classE]
  · simp [intPair, Fin.sum_univ_succ, classL, classC', classH', classH, classE]
  · intro m k _
    unfold intPair
    simp [Fin.sum_univ_succ, classL, classC', classH', classH, classE]
    omega

/-! ### Part 2: `ℤ/2ℤ`-graded descent of finite generation -/

private lemma gen_zero {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {S : List R} : GeneratedBy φ S 0 := by
  simpa using (GeneratedBy.scalar (φ := φ) (S := S) (0 : k))

private lemma gen_one {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {S : List R} : GeneratedBy φ S 1 := by
  simpa using (GeneratedBy.scalar (φ := φ) (S := S) (1 : k))

private lemma gen_list_sum {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {S : List R} {L : List R} (hL : ∀ x ∈ L, GeneratedBy φ S x) :
    GeneratedBy φ S L.sum := by
  induction L with
  | nil => exact gen_zero
  | cons a t ih =>
    simp only [List.sum_cons]
    exact GeneratedBy.add (hL a (by simp)) (ih fun x hx => hL x (by simp [hx]))

private lemma gen_mono {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {S₁ S₂ : List R} (h : ∀ s ∈ S₁, GeneratedBy φ S₂ s)
    {x : R} (hx : GeneratedBy φ S₁ x) : GeneratedBy φ S₂ x := by
  induction hx with
  | scalar c => exact GeneratedBy.scalar c
  | gen hs => exact h _ hs
  | add _ _ ih1 ih2 => exact GeneratedBy.add ih1 ih2
  | mul _ _ ih1 ih2 => exact GeneratedBy.mul ih1 ih2

private lemma even_neg {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} (Z : Z2GradedAlgebra φ) {x : R} (hx : Z.even x) : Z.even (-x) := by
  have h : φ (-1 : k) * x = -x := by
    rw [map_neg, map_one, neg_mul, one_mul]
  rw [← h]
  exact Z.even_mul_even (Z.scalar_even (-1)) hx

private lemma odd_zero {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} (Z : Z2GradedAlgebra φ) : Z.odd 0 := by
  rcases Z.decomp 0 with ⟨e, o, he, ho, h0⟩
  have hoe : o = -e := by
    have h1 : e + o = 0 := h0.symm
    calc
      o = (-e) + (e + o) := by rw [← add_assoc, neg_add_cancel, zero_add]
      _ = (-e) + 0 := by rw [h1]
      _ = -e := add_zero _
  have heo : Z.even o := hoe ▸ even_neg Z he
  have ho0 : o = 0 := Z.disjoint o heo ho
  exact ho0 ▸ ho

private def OddLinearComb {k R : Type*} [CommRing k] [CommRing R]
    (φ : k →+* R) (T O_gens : List R) (o : R) : Prop :=
  ∃ ps : List (R × R),
    (∀ p ∈ ps, GeneratedBy φ T p.1 ∧ p.2 ∈ O_gens) ∧
    o = (ps.map fun p => p.1 * p.2).sum

private lemma oddLC_zero {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {T O_gens : List R} : OddLinearComb φ T O_gens 0 :=
  ⟨[], by simp, by simp⟩

private lemma oddLC_single {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {T O_gens : List R} {s : R} (hs : s ∈ O_gens) :
    OddLinearComb φ T O_gens s :=
  ⟨[(1, s)], by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨gen_one, hs⟩, by simp⟩

private lemma oddLC_add {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {T O_gens : List R} {o₁ o₂ : R}
    (h₁ : OddLinearComb φ T O_gens o₁) (h₂ : OddLinearComb φ T O_gens o₂) :
    OddLinearComb φ T O_gens (o₁ + o₂) := by
  rcases h₁ with ⟨ps₁, hps₁, rfl⟩
  rcases h₂ with ⟨ps₂, hps₂, rfl⟩
  refine ⟨ps₁ ++ ps₂, ?_, by simp [List.map_append, List.sum_append]⟩
  intro p hp
  rcases List.mem_append.mp hp with hp₁ | hp₂
  · exact hps₁ p hp₁
  · exact hps₂ p hp₂

private lemma oddLC_mul_left {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {T O_gens : List R} {a o : R}
    (ha : GeneratedBy φ T a) (ho : OddLinearComb φ T O_gens o) :
    OddLinearComb φ T O_gens (a * o) := by
  rcases ho with ⟨ps, hps, rfl⟩
  refine ⟨ps.map fun p => (a * p.1, p.2), ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact ⟨GeneratedBy.mul ha (hps p hp).1, (hps p hp).2⟩
  · induction ps with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [← mul_assoc]
      exact congrArg ((a * p.1 * p.2) + ·) (ih fun q hq => hps q (by simp [hq]))

private lemma gen_mul_oddLC_single {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {T O_gens : List R}
    (hprod : ∀ o₁ ∈ O_gens, ∀ o₂ ∈ O_gens, o₁ * o₂ ∈ T)
    {a g₁ : R} (ha : GeneratedBy φ T a) (hg₁ : g₁ ∈ O_gens)
    {ps₂ : List (R × R)} (hps₂ : ∀ p ∈ ps₂, GeneratedBy φ T p.1 ∧ p.2 ∈ O_gens) :
    GeneratedBy φ T ((a * g₁) * (ps₂.map fun p => p.1 * p.2).sum) := by
  induction ps₂ with
  | nil =>
    simp only [List.map_nil, List.sum_nil, mul_zero]
    exact gen_zero
  | cons q rest ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hq := hps₂ q (by simp)
    have hterm : (a * g₁) * (q.1 * q.2) = (a * q.1) * (g₁ * q.2) := by
      rw [mul_assoc, mul_left_comm g₁ q.1 q.2, ← mul_assoc]
    have h1 : GeneratedBy φ T ((a * g₁) * (q.1 * q.2)) := by
      rw [hterm]
      exact GeneratedBy.mul (GeneratedBy.mul ha hq.1) (GeneratedBy.gen (hprod g₁ hg₁ q.2 hq.2))
    exact GeneratedBy.add h1 (ih fun p hp => hps₂ p (by simp [hp]))

private lemma oddLC_mul_oddLC {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {T O_gens : List R}
    (hprod : ∀ o₁ ∈ O_gens, ∀ o₂ ∈ O_gens, o₁ * o₂ ∈ T)
    {o₁ o₂ : R}
    (h₁ : OddLinearComb φ T O_gens o₁) (h₂ : OddLinearComb φ T O_gens o₂) :
    GeneratedBy φ T (o₁ * o₂) := by
  rcases h₁ with ⟨ps₁, hps₁, rfl⟩
  rcases h₂ with ⟨ps₂, hps₂, rfl⟩
  induction ps₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_mul]
    exact gen_zero
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    have hp := hps₁ p (by simp)
    exact GeneratedBy.add
      (gen_mul_oddLC_single hprod hp.1 hp.2 hps₂)
      (ih fun q hq => hps₁ q (by simp [hq]))

private lemma gen_even_of_even_gens {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} (Z : Z2GradedAlgebra φ) {T : List R}
    (hT : ∀ t ∈ T, Z.even t) {x : R} (hx : GeneratedBy φ T x) : Z.even x := by
  induction hx with
  | scalar c => exact Z.scalar_even c
  | gen hs => exact hT _ hs
  | add _ _ ih1 ih2 => exact Z.even_add ih1 ih2
  | mul _ _ ih1 ih2 => exact Z.even_mul_even ih1 ih2

private lemma oddLC_is_odd {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} (Z : Z2GradedAlgebra φ) {T O_gens : List R}
    (hT : ∀ t ∈ T, Z.even t) (hO : ∀ o ∈ O_gens, Z.odd o)
    {o : R} (ho : OddLinearComb φ T O_gens o) : Z.odd o := by
  rcases ho with ⟨ps, hps, rfl⟩
  induction ps with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact odd_zero Z
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp := hps p (by simp)
    exact Z.odd_add
      (Z.even_mul_odd (gen_even_of_even_gens Z hT hp.1) (hO p.2 hp.2))
      (ih fun q hq => hps q (by simp [hq]))

private lemma z2_graded_descent {k R : Type*} [CommRing k] [CommRing R]
    (φ : k →+* R) (Z : Z2GradedAlgebra φ)
    (hfg : IsFinitelyGeneratedSub φ (fun _ => True)) :
    IsFinitelyGeneratedSub φ Z.even := by
  rcases hfg with ⟨S, _, hSgen⟩
  let eOf : R → R := fun r => Classical.choose (Z.decomp r)
  let oOf : R → R := fun r => Classical.choose (Classical.choose_spec (Z.decomp r))
  have hEO : ∀ r : R, Z.even (eOf r) ∧ Z.odd (oOf r) ∧ r = eOf r + oOf r :=
    fun r => Classical.choose_spec (Classical.choose_spec (Z.decomp r))
  let E_gens : List R := S.map eOf
  let O_gens : List R := S.map oOf
  let T : List R := E_gens ++ (O_gens.flatMap fun o₁ => O_gens.map fun o₂ => o₁ * o₂)
  have hTeven : ∀ t ∈ T, Z.even t := by
    intro t ht
    rcases List.mem_append.mp ht with hE | hOO
    · rcases List.mem_map.mp hE with ⟨s, _, rfl⟩
      exact (hEO s).1
    · rcases List.mem_flatMap.mp hOO with ⟨o₁, ho₁, h₂⟩
      rcases List.mem_map.mp h₂ with ⟨o₂, ho₂, rfl⟩
      rcases List.mem_map.mp ho₁ with ⟨s₁, _, rfl⟩
      rcases List.mem_map.mp ho₂ with ⟨s₂, _, rfl⟩
      exact Z.odd_mul_odd (hEO s₁).2.1 (hEO s₂).2.1
  have hOodd : ∀ o ∈ O_gens, Z.odd o := by
    intro o ho
    rcases List.mem_map.mp ho with ⟨s, _, rfl⟩
    exact (hEO s).2.1
  have hprod : ∀ o₁ ∈ O_gens, ∀ o₂ ∈ O_gens, o₁ * o₂ ∈ T := by
    intro o₁ ho₁ o₂ ho₂
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨o₁, ho₁, List.mem_map.mpr ⟨o₂, ho₂, rfl⟩⟩
  have hrep : ∀ r : R, GeneratedBy φ S r →
      ∃ e o : R, r = e + o ∧ GeneratedBy φ T e ∧ OddLinearComb φ T O_gens o := by
    intro r hr
    induction hr with
    | scalar c =>
      exact ⟨φ c, 0, (add_zero _).symm, GeneratedBy.scalar c, oddLC_zero⟩
    | @gen s hs =>
      refine ⟨eOf s, oOf s, (hEO s).2.2, ?_, ?_⟩
      · apply GeneratedBy.gen
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨s, hs, rfl⟩
      · exact oddLC_single (List.mem_map.mpr ⟨s, hs, rfl⟩)
    | add _ _ ih1 ih2 =>
      rcases ih1 with ⟨e₁, o₁, rfl, he₁, ho₁⟩
      rcases ih2 with ⟨e₂, o₂, rfl, he₂, ho₂⟩
      refine ⟨e₁ + e₂, o₁ + o₂, ?_, GeneratedBy.add he₁ he₂, oddLC_add ho₁ ho₂⟩
      rw [add_assoc, add_left_comm o₁ e₂ o₂, ← add_assoc]
    | mul _ _ ih1 ih2 =>
      rcases ih1 with ⟨e₁, o₁, rfl, he₁, ho₁⟩
      rcases ih2 with ⟨e₂, o₂, rfl, he₂, ho₂⟩
      refine ⟨e₁ * e₂ + o₁ * o₂, e₁ * o₂ + e₂ * o₁, ?_,
        GeneratedBy.add (GeneratedBy.mul he₁ he₂) (oddLC_mul_oddLC hprod ho₁ ho₂),
        oddLC_add (oddLC_mul_left he₁ ho₂) (oddLC_mul_left he₂ ho₁)⟩
      calc
        (e₁ + o₁) * (e₂ + o₂) = (e₁ * e₂ + e₁ * o₂) + (e₂ * o₁ + o₁ * o₂) := by
          rw [add_mul, mul_add, mul_add, mul_comm o₁ e₂]
        _ = e₁ * e₂ + (e₁ * o₂ + (o₁ * o₂ + e₂ * o₁)) := by
          rw [add_assoc, add_comm (e₂ * o₁) (o₁ * o₂)]
        _ = (e₁ * e₂ + o₁ * o₂) + (e₁ * o₂ + e₂ * o₁) := by
          rw [add_left_comm (e₁ * o₂) (o₁ * o₂) (e₂ * o₁), ← add_assoc]
  refine ⟨T, hTeven, ?_⟩
  intro r hrEven
  rcases hrep r (hSgen r trivial) with ⟨e, o, hreo, heT, hoLC⟩
  have heEven : Z.even e := gen_even_of_even_gens Z hTeven heT
  have hoOdd : Z.odd o := oddLC_is_odd Z hTeven hOodd hoLC
  have hoEq : o = r + (-e) := by
    calc
      o = (e + o) + (-e) := by rw [add_comm e o, add_assoc, add_neg_cancel, add_zero]
      _ = r + (-e) := by rw [← hreo]
  have hoEven : Z.even o := hoEq ▸ Z.even_add hrEven (even_neg Z heEven)
  have ho0 : o = 0 := Z.disjoint o hoEven hoOdd
  have hre : r = e := by rw [hreo, ho0, add_zero]
  exact hre ▸ heT

/-! ### Part 3: Zariski-Wilson valuation criterion for non-finite generation -/

private def maxDeg {R : Type*} : List (ℕ × R) → ℕ
  | [] => 1
  | (d, _) :: rest => max d (maxDeg rest)

private lemma le_maxDeg {R : Type*} {H : List (ℕ × R)} {p : ℕ × R} (hp : p ∈ H) :
    p.1 ≤ maxDeg H := by
  induction H with
  | nil => simp at hp
  | cons q rest ih =>
    rcases q with ⟨d, x⟩
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact le_max_left d (maxDeg rest)
    · exact le_trans (ih hrest) (le_max_right d (maxDeg rest))

private lemma extract_homog_gens {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {P : R → Prop} {slope bound : ℕ}
    (G : GradedValuationSubalgebra φ P slope bound)
    (S : List R) (hSP : ∀ s ∈ S, P s) :
    ∃ H : List (ℕ × R),
      (∀ p ∈ H, G.piece p.1 p.2) ∧
      (∀ s ∈ S, GeneratedBy φ (H.map Prod.snd) s) := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons s rest ih =>
    rcases G.piece_decomp s (hSP s (by simp)) with ⟨fs, hfs_piece, hs_sum⟩
    rcases ih (fun t ht => hSP t (by simp [ht])) with ⟨H', hH'_piece, hH'_gen⟩
    refine ⟨fs ++ H', ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hfs_piece p h1
      · exact hH'_piece p h2
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | hrest
      · rw [hs_sum]
        apply gen_list_sum
        intro y hy
        apply GeneratedBy.gen
        rw [List.map_append]
        exact List.mem_append_left _ hy
      · exact gen_mono (fun y hy => GeneratedBy.gen (by
          rw [List.map_append]
          exact List.mem_append_right _ hy)) (hH'_gen t hrest)

private def GoodTerm {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {P : R → Prop} {slope bound : ℕ}
    (G : GradedValuationSubalgebra φ P slope bound) (D : ℕ) (p : ℕ × R) : Prop :=
  G.piece p.1 p.2 ∧ (p.2 ≠ 0 → (slope * D + 1) * p.1 ≤ D * G.val p.2)

private lemma mul_list_sum_pair {R : Type*} [CommRing R]
    (L₁ L₂ : List (ℕ × R)) :
    (L₁.map Prod.snd).sum * (L₂.map Prod.snd).sum =
      ((L₁.flatMap fun p => L₂.map fun q => (p.1 + q.1, p.2 * q.2)).map Prod.snd).sum := by
  induction L₁ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append, add_mul, ih]
    congr 1
    clear ih
    induction L₂ with
    | nil => simp
    | cons q rest₂ ih₂ =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih₂]

private lemma good_rep_of_gen {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {P : R → Prop} {slope bound : ℕ}
    (G : GradedValuationSubalgebra φ P slope bound)
    {H : List (ℕ × R)} (hH : ∀ p ∈ H, G.piece p.1 p.2)
    {x : R} (hx : GeneratedBy φ (H.map Prod.snd) x) :
    ∃ L : List (ℕ × R),
      (∀ p ∈ L, GoodTerm G (maxDeg H) p) ∧
      x = (L.map Prod.snd).sum := by
  let D := maxDeg H
  induction hx with
  | scalar c =>
    refine ⟨[(0, φ c)], ?_, by simp⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨G.scalar_piece c, fun _ => by simp⟩
  | @gen s hs =>
    rcases List.mem_map.mp hs with ⟨p, hpH, rfl⟩
    refine ⟨[p], ?_, by simp⟩
    intro q hq
    rw [List.mem_singleton.mp hq]
    refine ⟨hH p hpH, ?_⟩
    intro hp0
    by_cases h0 : p.1 = 0
    · rw [h0]; simp
    · have h1 : 1 ≤ p.1 := Nat.pos_of_ne_zero h0
      have hdeg : p.1 ≤ D := le_maxDeg hpH
      have hex : slope * p.1 + 1 ≤ G.val p.2 := G.excess_pos h1 (hH p hpH) hp0
      have hmul : D * (slope * p.1 + 1) ≤ D * G.val p.2 := Nat.mul_le_mul_left D hex
      have hlhs : (slope * D + 1) * p.1 ≤ D * (slope * p.1 + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have hcomm : slope * D * p.1 = D * (slope * p.1) := by
          rw [Nat.mul_assoc, Nat.mul_comm slope (D * p.1), Nat.mul_assoc,
            Nat.mul_comm p.1 slope]
        rw [hcomm]
        exact Nat.add_le_add_left hdeg _
      exact le_trans hlhs hmul
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨L₁, hL₁, rfl⟩
    rcases ih2 with ⟨L₂, hL₂, rfl⟩
    refine ⟨L₁ ++ L₂, ?_, by simp [List.map_append, List.sum_append]⟩
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hL₁ p h1
    · exact hL₂ p h2
  | mul _ _ ih1 ih2 =>
    rcases ih1 with ⟨L₁, hL₁, rfl⟩
    rcases ih2 with ⟨L₂, hL₂, rfl⟩
    refine ⟨L₁.flatMap fun p => L₂.map fun q => (p.1 + q.1, p.2 * q.2), ?_,
      mul_list_sum_pair L₁ L₂⟩
    intro r hr
    rcases List.mem_flatMap.mp hr with ⟨p, hp, hq'⟩
    rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
    have hgp := hL₁ p hp
    have hgq := hL₂ q hq
    refine ⟨G.piece_mul hgp.1 hgq.1, ?_⟩
    intro hpq0
    have hp0 : p.2 ≠ 0 := fun h => hpq0 (by simp [h])
    have hq0 : q.2 ≠ 0 := fun h => hpq0 (by simp [h])
    rw [G.val_mul hpq0, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (hgp.2 hp0) (hgq.2 hq0)

private lemma val_list_sum_bound {k R : Type*} [CommRing k] [CommRing R]
    {φ : k →+* R} {P : R → Prop} {slope bound : ℕ}
    (G : GradedValuationSubalgebra φ P slope bound)
    {D K : ℕ} {ys : List R}
    (hys : ∀ y ∈ ys, y ≠ 0 → K ≤ D * G.val y) (hsum : ys.sum ≠ 0) :
    K ≤ D * G.val ys.sum := by
  induction ys with
  | nil => exact absurd rfl hsum
  | cons y rest ih =>
    simp only [List.sum_cons] at hsum ⊢
    by_cases hy0 : y = 0
    · rw [hy0, zero_add] at hsum ⊢
      exact ih (fun z hz => hys z (by simp [hz])) hsum
    · by_cases hrest0 : rest.sum = 0
      · rw [hrest0, add_zero]
        exact hys y (by simp) hy0
      · have hyK : K ≤ D * G.val y := hys y (by simp) hy0
        have hrestK : K ≤ D * G.val rest.sum :=
          ih (fun z hz => hys z (by simp [hz])) hrest0
        have hmin : min (G.val y) (G.val rest.sum) ≤ G.val (y + rest.sum) :=
          G.val_add hy0 hrest0 hsum
        rcases le_total (G.val y) (G.val rest.sum) with hle | hle
        · rw [min_eq_left hle] at hmin
          exact le_trans hyK (Nat.mul_le_mul_left D hmin)
        · rw [min_eq_right hle] at hmin
          exact le_trans hrestK (Nat.mul_le_mul_left D hmin)

private lemma zariski_wilson_not_fg {k R : Type*} [CommRing k] [CommRing R]
    (φ : k →+* R) (P : R → Prop) (slope bound : ℕ)
    (hG : Nonempty (GradedValuationSubalgebra φ P slope bound)) :
    ¬ IsFinitelyGeneratedSub φ P := by
  rcases hG with ⟨G⟩
  intro hfg
  rcases hfg with ⟨S, hSP, hSgen⟩
  rcases extract_homog_gens G S hSP with ⟨H, hH_piece, hH_gen⟩
  let D := maxDeg H
  rcases G.sharp (D * bound + 1) with ⟨m, hm_ge, x, hx_piece, hx_ne, hx_val⟩
  have hx_gen : GeneratedBy φ (H.map Prod.snd) x :=
    gen_mono hH_gen (hSgen x (G.piece_sub hx_piece))
  rcases good_rep_of_gen G hH_piece hx_gen with ⟨L, hL_good, hx_sum⟩
  have hneg_piece : G.piece m (-x) := by
    have hmul : φ (-1 : k) * x = -x := by
      rw [map_neg, map_one, neg_mul, one_mul]
    have h0m : 0 + m = m := Nat.zero_add m
    rw [← hmul, ← h0m]
    exact G.piece_mul (G.scalar_piece (-1)) hx_piece
  have hzero_sum : (((m, -x) :: L).map Prod.snd).sum = 0 := by
    simp only [List.map_cons, List.sum_cons, ← hx_sum, neg_add_cancel]
  have hall_piece : ∀ p ∈ (m, -x) :: L, G.piece p.1 p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hL
    · exact hneg_piece
    · exact (hL_good p hL).1
  have hfilt := G.piece_direct ((m, -x) :: L) hall_piece hzero_sum m
  have hfilt_cons : ((m, -x) :: L).filter (fun p => p.1 == m) =
      (m, -x) :: L.filter (fun p => p.1 == m) := by
    simp
  rw [hfilt_cons, List.map_cons, List.sum_cons] at hfilt
  have hx_filt : x = ((L.filter fun p => p.1 == m).map Prod.snd).sum := by
    calc
      x = x + ((-x) + ((L.filter fun p => p.1 == m).map Prod.snd).sum) := by
        rw [hfilt, add_zero]
      _ = ((L.filter fun p => p.1 == m).map Prod.snd).sum := by
        rw [← add_assoc, add_neg_cancel, zero_add]
  have hys_bound : ∀ y ∈ (L.filter fun p => p.1 == m).map Prod.snd,
      y ≠ 0 → (slope * D + 1) * m ≤ D * G.val y := by
    intro y hy hy0
    rcases List.mem_map.mp hy with ⟨p, hp_filt, rfl⟩
    have hp_mem := List.mem_filter.mp hp_filt
    have hpm : p.1 = m := beq_iff_eq.mp hp_mem.2
    rw [← hpm]
    exact (hL_good p hp_mem.1).2 hy0
  have hsum_ne : ((L.filter fun p => p.1 == m).map Prod.snd).sum ≠ 0 := by
    rw [← hx_filt]
    exact hx_ne
  have hlower : (slope * D + 1) * m ≤ D * G.val x := by
    rw [hx_filt]
    exact val_list_sum_bound G hys_bound hsum_ne
  have hupper : D * G.val x ≤ D * (slope * m + bound) := Nat.mul_le_mul_left D hx_val
  have hcomb : (slope * D + 1) * m ≤ D * (slope * m + bound) := le_trans hlower hupper
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul] at hcomb
  have hcomm : slope * D * m = D * (slope * m) := by
    rw [Nat.mul_assoc, Nat.mul_comm slope (D * m), Nat.mul_assoc, Nat.mul_comm m slope]
  rw [hcomm] at hcomb
  have hle : m ≤ D * bound := Nat.le_of_add_le_add_left hcomb
  omega

end OMA.P_mo_112504

theorem OMA.solution : type_of% @OMA.S_mo_112504.main := by
  refine ⟨OMA.P_mo_112504.picard_identities, ?_, ?_, ?_⟩
  · intro k R _ _ φ Z hfg
    exact OMA.P_mo_112504.z2_graded_descent φ Z hfg
  · intro k R _ _ φ P slope bound hG
    exact OMA.P_mo_112504.zariski_wilson_not_fg φ P slope bound hG
  · intro k R _ _ φ Z hG
    have hEven : ¬ OMA.S_mo_112504.IsFinitelyGeneratedSub φ Z.even :=
      OMA.P_mo_112504.zariski_wilson_not_fg φ Z.even 1 1 hG
    exact ⟨hEven, fun hAll => hEven (OMA.P_mo_112504.z2_graded_descent φ Z hAll)⟩
