import OMAStatements.S_mo_414239

namespace OMA.S_mo_414239

/-! ## Part 1 Proof: `SL_2(Z)` Trace Conjugation Invariance and Monodromy Obstruction -/

private lemma matMul_assoc (A B C : Mat2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A; cases B; cases C
  dsimp only [matMul]
  congr 1 <;> ring

private lemma matMul_id_left (M : Mat2) : matMul matId M = M := by
  cases M
  dsimp only [matMul, matId]
  congr 1 <;> ring

private lemma matMul_id_right (M : Mat2) : matMul M matId = M := by
  cases M
  dsimp only [matMul, matId]
  congr 1 <;> ring

private lemma trace_conj_invariant (P M₁ M₂ : Mat2)
    (hP : IsSL2 P) (hconj : matMul P M₁ = matMul M₂ P) :
    matTrace M₁ = matTrace M₂ := by
  cases P with
  | mk p q r s =>
    cases M₁ with
    | mk a₁ b₁ c₁ d₁ =>
      cases M₂ with
      | mk a₂ b₂ c₂ d₂ =>
        dsimp only [IsSL2, matDet] at hP
        dsimp only [matMul] at hconj
        have h11 : p * a₁ + q * c₁ = a₂ * p + b₂ * r := congrArg Mat2.a hconj
        have h12 : p * b₁ + q * d₁ = a₂ * q + b₂ * s := congrArg Mat2.b hconj
        have h21 : r * a₁ + s * c₁ = c₂ * p + d₂ * r := congrArg Mat2.c hconj
        have h22 : r * b₁ + s * d₁ = c₂ * q + d₂ * s := congrArg Mat2.d hconj
        dsimp only [matTrace]
        calc
          a₁ + d₁ = (p * s - q * r) * (a₁ + d₁) := by rw [hP]; ring
          _ = s * (p * a₁ + q * c₁) - q * (r * a₁ + s * c₁) -
              r * (p * b₁ + q * d₁) + p * (r * b₁ + s * d₁) := by ring
          _ = s * (a₂ * p + b₂ * r) - q * (c₂ * p + d₂ * r) -
              r * (a₂ * q + b₂ * s) + p * (c₂ * q + d₂ * s) := by rw [h11, h12, h21, h22]
          _ = (p * s - q * r) * (a₂ + d₂) := by ring
          _ = a₂ + d₂ := by rw [hP]; ring

private theorem part1_proof : Part1 := by
  refine ⟨?_, trace_conj_invariant, ?_⟩
  · intro F
    cases F with
    | iso f => cases f <;> rfl
    | In n => dsimp only [IsSL2, matDet, kodairaMonodromy]; ring
    | InStar n => dsimp only [IsSL2, matDet, kodairaMonodromy]; ring
  · intro f
    cases f with
    | I0Star =>
      refine ⟨rfl, ?_, by decide, ?_⟩
      · intro k hk1 hk2
        dsimp only [isoOrder] at hk2
        have hk : k = 1 := by omega
        subst hk; decide
      · intro ⟨P, hP, hconj⟩
        have ht := trace_conj_invariant P _ matId hP hconj
        revert ht; decide
    | II =>
      refine ⟨rfl, ?_, by decide, ?_⟩
      · intro k hk1 hk2
        dsimp only [isoOrder] at hk2
        match k with
        | 1 => decide
        | 2 => decide
        | 3 => decide
        | 4 => decide
        | 5 => decide
        | 0 => omega
        | k + 6 => omega
      · intro ⟨P, hP, hconj⟩
        have ht := trace_conj_invariant P _ matId hP hconj
        revert ht; decide
    | IIStar =>
      refine ⟨rfl, ?_, by decide, ?_⟩
      · intro k hk1 hk2
        dsimp only [isoOrder] at hk2
        match k with
        | 1 => decide
        | 2 => decide
        | 3 => decide
        | 4 => decide
        | 5 => decide
        | 0 => omega
        | k + 6 => omega
      · intro ⟨P, hP, hconj⟩
        have ht := trace_conj_invariant P _ matId hP hconj
        revert ht; decide
    | III =>
      refine ⟨rfl, ?_, by decide, ?_⟩
      · intro k hk1 hk2
        dsimp only [isoOrder] at hk2
        match k with
        | 1 => decide
        | 2 => decide
        | 3 => decide
        | 0 => omega
        | k + 4 => omega
      · intro ⟨P, hP, hconj⟩
        have ht := trace_conj_invariant P _ matId hP hconj
        revert ht; decide
    | IIIStar =>
      refine ⟨rfl, ?_, by decide, ?_⟩
      · intro k hk1 hk2
        dsimp only [isoOrder] at hk2
        match k with
        | 1 => decide
        | 2 => decide
        | 3 => decide
        | 0 => omega
        | k + 4 => omega
      · intro ⟨P, hP, hconj⟩
        have ht := trace_conj_invariant P _ matId hP hconj
        revert ht; decide
    | IV =>
      refine ⟨rfl, ?_, by decide, ?_⟩
      · intro k hk1 hk2
        dsimp only [isoOrder] at hk2
        match k with
        | 1 => decide
        | 2 => decide
        | 0 => omega
        | k + 3 => omega
      · intro ⟨P, hP, hconj⟩
        have ht := trace_conj_invariant P _ matId hP hconj
        revert ht; decide
    | IVStar =>
      refine ⟨rfl, ?_, by decide, ?_⟩
      · intro k hk1 hk2
        dsimp only [isoOrder] at hk2
        match k with
        | 1 => decide
        | 2 => decide
        | 0 => omega
        | k + 3 => omega
      · intro ⟨P, hP, hconj⟩
        have ht := trace_conj_invariant P _ matId hP hconj
        revert ht; decide

/-! ## Part 2 Proof: Forced Dual Singular Fiber at Infinity -/

private theorem part2_proof : Part2 := by
  intro f
  cases f <;> refine ⟨rfl, rfl, fun g hg => ?_⟩ <;> cases g <;> first | rfl | exact absurd hg (by decide)

/-! ## Part 3 Proof: `SL_2(Z)` Presentation, Abelianization, and Mod-12 Theorem -/

private lemma evalWord_append (u v : SL2Word) :
    evalWord (u ++ v) = matMul (evalWord u) (evalWord v) := by
  induction u with
  | nil => exact (matMul_id_left (evalWord v)).symm
  | cons g gs ih =>
    dsimp only [List.cons_append, evalWord]
    rw [ih, matMul_assoc]

private lemma abelWord_append (u v : SL2Word) :
    abelWord (u ++ v) = abelWord u + abelWord v := by
  induction u with
  | nil => dsimp only [List.nil_append, abelWord]; ring
  | cons g gs ih =>
    dsimp only [List.cons_append, abelWord]
    rw [ih]
    ring

private lemma abelWord_inv (u : SL2Word) :
    (abelWord u + abelWord (invWord u)) % 12 = 0 := by
  induction u with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [abelWord, invWord]
    rw [abelWord_append]
    dsimp only [abelWord]
    have hg : (abelGen g + abelGen (invGen g)) % 12 = 0 := by
      cases g <;> rfl
    have hsum : abelGen g + abelWord gs + (abelWord (invWord gs) + (abelGen (invGen g) + 0)) =
        (abelGen g + abelGen (invGen g)) + (abelWord gs + abelWord (invWord gs)) := by ring
    rw [hsum]
    omega

private lemma evalWord_rel (w₁ w₂ : SL2Word) (h : SL2Rel w₁ w₂) :
    evalWord w₁ = evalWord w₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => rw [evalWord_append, evalWord_append, ih₁, ih₂]
  | cancel_S => rfl
  | cancel_SInv => rfl
  | cancel_T => rfl
  | cancel_TInv => rfl
  | rel_S4 => rfl
  | rel_S2_ST3 => rfl

private lemma abelWord_rel (w₁ w₂ : SL2Word) (h : SL2Rel w₁ w₂) :
    (abelWord w₁) % 12 = (abelWord w₂) % 12 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ =>
    rw [abelWord_append, abelWord_append]
    omega
  | cancel_S => rfl
  | cancel_SInv => rfl
  | cancel_T => rfl
  | cancel_TInv => rfl
  | rel_S4 => rfl
  | rel_S2_ST3 => rfl

private lemma evalWord_replicate_T (n : Nat) :
    evalWord (List.replicate n .T) = ⟨1, (n : Int), 0, 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [List.replicate, evalWord]
    rw [ih]
    dsimp only [evalGen, matT, matMul]
    congr 1 <;> push_cast <;> ring

private lemma abelWord_replicate_T (n : Nat) :
    abelWord (List.replicate n .T) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [List.replicate, abelWord, abelGen]
    rw [ih]
    push_cast
    ring

private lemma kodairaWord_spec (F : KodairaFiber) :
    evalWord (kodairaWord F) = kodairaMonodromy F ∧
    (kodairaEuler F : Int) % 12 = (abelWord (kodairaWord F)) % 12 := by
  cases F with
  | iso f => cases f <;> exact ⟨rfl, rfl⟩
  | In n =>
    exact ⟨evalWord_replicate_T n, by dsimp only [kodairaEuler, kodairaWord]; rw [abelWord_replicate_T]⟩
  | InStar n =>
    constructor
    · dsimp only [kodairaWord, kodairaMonodromy]
      rw [evalWord_append, evalWord_replicate_T]
      dsimp only [evalWord, evalGen, matS, matMul, matId]
      congr 1 <;> ring
    · dsimp only [kodairaWord, kodairaEuler]
      rw [abelWord_append, abelWord_replicate_T]
      dsimp only [abelWord, abelGen]
      push_cast
      omega

private lemma euler_sum_mod12 (fs : List KodairaFiber) :
    ((listNatSum (fs.map kodairaEuler) : Nat) : Int) % 12 =
    (abelWord (fs.flatMap kodairaWord)) % 12 := by
  induction fs with
  | nil => rfl
  | cons F rest ih =>
    dsimp only [List.map, listNatSum]
    rw [List.flatMap_cons, abelWord_append]
    have hF := (kodairaWord_spec F).2
    push_cast
    omega

private theorem part3_proof : Part3 := by
  refine ⟨evalWord_rel, abelWord_rel, ?_, kodairaWord_spec, ?_⟩
  · intro u w
    rw [abelWord_append, abelWord_append]
    have hinv := abelWord_inv u
    omega
  · intro fs hrel
    have hmod := abelWord_rel _ _ hrel
    dsimp only [abelWord] at hmod
    have hsum := euler_sum_mod12 fs
    have hz : ((listNatSum (fs.map kodairaEuler) : Nat) : Int) % 12 = 0 := by omega
    have hnat : listNatSum (fs.map kodairaEuler) % 12 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hnat

/-! ## Part 4 Proof: Minimal Weierstrass Models over `P^1` and Noether's Formula -/

private theorem part4_proof : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨i, hi⟩
    match i with
    | 0 => exact ⟨rfl, rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl, rfl⟩
    | 2 => exact ⟨rfl, rfl, rfl⟩
    | 3 => exact ⟨rfl, rfl, rfl⟩
    | 4 => exact ⟨rfl, rfl, rfl⟩
    | i + 5 => omega
  · intro ⟨i, hi⟩
    match i with
    | 0 => exact ⟨rfl, rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl, rfl⟩
    | 2 => exact ⟨rfl, rfl, rfl⟩
    | i + 3 => omega
  · intro f
    cases f <;> decide

end OMA.S_mo_414239

theorem OMA.solution : type_of% @OMA.S_mo_414239.main :=
  ⟨OMA.S_mo_414239.part1_proof,
   OMA.S_mo_414239.part2_proof,
   OMA.S_mo_414239.part3_proof,
   OMA.S_mo_414239.part4_proof⟩
