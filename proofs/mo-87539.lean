import OMAStatements.S_mo_87539

/-!
# Proof for mo-87539: A natural mod-n representation of the automorphisms of an elliptic curve

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of
`OMA.S_mo_87539.main`.
-/

namespace OMA.P_mo_87539

open OMA.S_mo_87539

/-! ## Section 1: Modular ring algebra on `Fin n` and `Mat2 n` -/

private lemma zAdd_assoc {n : Nat} (a b c : Fin n) :
    zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  apply Fin.ext
  change ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma zAdd_comm {n : Nat} (a b : Fin n) : zAdd a b = zAdd b a := by
  apply Fin.ext
  change (a.val + b.val) % n = (b.val + a.val) % n
  rw [Nat.add_comm]

private lemma zZero_add {n : Nat} (hn : 2 ≤ n) (a : Fin n) : zAdd (zZero n hn) a = a := by
  apply Fin.ext
  change (0 + a.val) % n = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]

private lemma zAdd_zero {n : Nat} (hn : 2 ≤ n) (a : Fin n) : zAdd a (zZero n hn) = a := by
  rw [zAdd_comm, zZero_add]

private lemma zAdd_left_neg {n : Nat} (hn : 2 ≤ n) (a : Fin n) :
    zAdd (zNeg a) a = zZero n hn := by
  apply Fin.ext
  change ((n - a.val) % n + a.val) % n = 0
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

private lemma zAdd_right_neg {n : Nat} (hn : 2 ≤ n) (a : Fin n) :
    zAdd a (zNeg a) = zZero n hn := by
  rw [zAdd_comm, zAdd_left_neg]

private lemma zNeg_zero {n : Nat} (hn : 2 ≤ n) : zNeg (zZero n hn) = zZero n hn := by
  apply Fin.ext
  change (n - 0) % n = 0
  rw [Nat.sub_zero, Nat.mod_self]

private lemma zNeg_zNeg {n : Nat} (hn : 2 ≤ n) (a : Fin n) : zNeg (zNeg a) = a := by
  have h1 := zAdd_left_neg hn (zNeg a)
  have h2 := zAdd_left_neg hn a
  have h3 := congrArg (fun z => zAdd z a) h1
  rw [zAdd_assoc, h2, zAdd_zero hn, zZero_add hn] at h3
  exact h3

private lemma zNeg_add {n : Nat} (hn : 2 ≤ n) (a b : Fin n) :
    zNeg (zAdd a b) = zAdd (zNeg a) (zNeg b) := by
  have hsum : zAdd (zAdd (zNeg a) (zNeg b)) (zAdd a b) = zZero n hn := by
    rw [zAdd_assoc, ← zAdd_assoc (zNeg b), zAdd_comm (zNeg b) a, zAdd_assoc a,
      zAdd_left_neg hn, zAdd_zero hn, zAdd_left_neg hn]
  have h1 := congrArg (fun z => zAdd (zNeg (zAdd a b)) z) hsum
  rw [zAdd_comm (zAdd (zNeg a) (zNeg b)), ← zAdd_assoc, zAdd_left_neg hn, zZero_add hn,
    zAdd_zero hn] at h1
  exact h1.symm

private lemma zMul_comm {n : Nat} (a b : Fin n) : zMul a b = zMul b a := by
  apply Fin.ext
  change (a.val * b.val) % n = (b.val * a.val) % n
  rw [Nat.mul_comm]

private lemma zMul_assoc {n : Nat} (a b c : Fin n) :
    zMul (zMul a b) c = zMul a (zMul b c) := by
  apply Fin.ext
  change ((a.val * b.val) % n * c.val) % n = (a.val * ((b.val * c.val) % n)) % n
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private lemma zOne_mul {n : Nat} (hn : 2 ≤ n) (a : Fin n) : zMul (zOne n hn) a = a := by
  apply Fin.ext
  change (1 * a.val) % n = a.val
  rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]

private lemma zMul_one {n : Nat} (hn : 2 ≤ n) (a : Fin n) : zMul a (zOne n hn) = a := by
  rw [zMul_comm, zOne_mul]

private lemma zZero_mul {n : Nat} (hn : 2 ≤ n) (a : Fin n) : zMul (zZero n hn) a = zZero n hn := by
  apply Fin.ext
  change (0 * a.val) % n = 0
  rw [Nat.zero_mul, Nat.zero_mod]

private lemma zMul_zero {n : Nat} (hn : 2 ≤ n) (a : Fin n) : zMul a (zZero n hn) = zZero n hn := by
  rw [zMul_comm, zZero_mul]

private lemma zLeft_distrib {n : Nat} (a b c : Fin n) :
    zMul a (zAdd b c) = zAdd (zMul a b) (zMul a c) := by
  apply Fin.ext
  change (a.val * ((b.val + c.val) % n)) % n = ((a.val * b.val) % n + (a.val * c.val) % n) % n
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

private lemma zRight_distrib {n : Nat} (a b c : Fin n) :
    zMul (zAdd a b) c = zAdd (zMul a c) (zMul b c) := by
  rw [zMul_comm, zLeft_distrib, zMul_comm c a, zMul_comm c b]

private lemma zMul_neg {n : Nat} (hn : 2 ≤ n) (a b : Fin n) :
    zMul a (zNeg b) = zNeg (zMul a b) := by
  have h1 : zAdd (zMul a (zNeg b)) (zMul a b) = zZero n hn := by
    rw [← zLeft_distrib, zAdd_left_neg hn, zMul_zero hn]
  have h2 := congrArg (fun z => zAdd z (zNeg (zMul a b))) h1
  rw [zAdd_assoc, zAdd_right_neg hn, zAdd_zero hn, zZero_add hn] at h2
  exact h2

private lemma zNeg_mul {n : Nat} (hn : 2 ≤ n) (a b : Fin n) :
    zMul (zNeg a) b = zNeg (zMul a b) := by
  rw [zMul_comm, zMul_neg hn, zMul_comm]

private lemma zSub_zero {n : Nat} (hn : 2 ≤ n) (a : Fin n) : zSub a (zZero n hn) = a := by
  unfold zSub
  rw [zNeg_zero hn, zAdd_zero hn]

private lemma zNeg_one_ne_one_iff {n : Nat} (hn : 2 ≤ n) :
    zNeg (zOne n hn) ≠ zOne n hn ↔ 3 ≤ n := by
  constructor
  · intro hne
    match n with
    | 2 =>
        have h2 : zNeg (zOne 2 hn) = zOne 2 hn := Fin.ext (by change (2 - 1) % 2 = 1; decide)
        exact absurd h2 hne
    | n + 3 => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
  · intro h3 heq
    have hv := congrArg Fin.val heq
    change (n - 1) % n = 1 at hv
    have hlt : n - 1 < n := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) (by decide)
    rw [Nat.mod_eq_of_lt hlt] at hv
    omega

private lemma zZero_ne_one {n : Nat} (hn : 2 ≤ n) : zZero n hn ≠ zOne n hn := by
  intro h
  have hv := congrArg Fin.val h
  exact Nat.zero_ne_one hv

private lemma zZero_ne_neg_one {n : Nat} (hn : 2 ≤ n) : zZero n hn ≠ zNeg (zOne n hn) := by
  intro h
  have h1 := congrArg zNeg h
  rw [zNeg_zero hn, zNeg_zNeg hn] at h1
  exact zZero_ne_one hn h1

private lemma mat2_ext {n : Nat} {M N : Mat2 n}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N
  dsimp only at ha hb hc hd
  rw [ha, hb, hc, hd]

private lemma matApply_id {n : Nat} (hn : 2 ≤ n) (v : Vec2 n) :
    matApply (matId n hn) v = v := by
  apply Prod.ext
  · change zAdd (zMul (zOne n hn) v.1) (zMul (zZero n hn) v.2) = v.1
    rw [zOne_mul hn, zZero_mul hn, zAdd_zero hn]
  · change zAdd (zMul (zZero n hn) v.1) (zMul (zOne n hn) v.2) = v.2
    rw [zZero_mul hn, zOne_mul hn, zZero_add hn]

private lemma matApply_mul {n : Nat} (M N : Mat2 n) (v : Vec2 n) :
    matApply (matMul M N) v = matApply M (matApply N v) := by
  apply Prod.ext
  · change zAdd (zMul (zAdd (zMul M.a N.a) (zMul M.b N.c)) v.1)
      (zMul (zAdd (zMul M.a N.b) (zMul M.b N.d)) v.2) =
      zAdd (zMul M.a (zAdd (zMul N.a v.1) (zMul N.b v.2)))
      (zMul M.b (zAdd (zMul N.c v.1) (zMul N.d v.2)))
    rw [zRight_distrib, zRight_distrib, zLeft_distrib, zLeft_distrib,
      zMul_assoc, zMul_assoc, zMul_assoc, zMul_assoc,
      zAdd_assoc, ← zAdd_assoc (zMul M.b (zMul N.c v.1)),
      zAdd_comm (zMul M.b (zMul N.c v.1)) (zMul M.a (zMul N.b v.2)),
      zAdd_assoc (zMul M.a (zMul N.b v.2)), ← zAdd_assoc]
  · change zAdd (zMul (zAdd (zMul M.c N.a) (zMul M.d N.c)) v.1)
      (zMul (zAdd (zMul M.c N.b) (zMul M.d N.d)) v.2) =
      zAdd (zMul M.c (zAdd (zMul N.a v.1) (zMul N.b v.2)))
      (zMul M.d (zAdd (zMul N.c v.1) (zMul N.d v.2)))
    rw [zRight_distrib, zRight_distrib, zLeft_distrib, zLeft_distrib,
      zMul_assoc, zMul_assoc, zMul_assoc, zMul_assoc,
      zAdd_assoc, ← zAdd_assoc (zMul M.d (zMul N.c v.1)),
      zAdd_comm (zMul M.d (zMul N.c v.1)) (zMul M.c (zMul N.b v.2)),
      zAdd_assoc (zMul M.c (zMul N.b v.2)), ← zAdd_assoc]

private lemma matApply_e1 {n : Nat} (hn : 2 ≤ n) (M : Mat2 n) :
    matApply M (e1 n hn) = (M.a, M.c) := by
  apply Prod.ext
  · change zAdd (zMul M.a (zOne n hn)) (zMul M.b (zZero n hn)) = M.a
    rw [zMul_one hn, zMul_zero hn, zAdd_zero hn]
  · change zAdd (zMul M.c (zOne n hn)) (zMul M.d (zZero n hn)) = M.c
    rw [zMul_one hn, zMul_zero hn, zAdd_zero hn]

private lemma matApply_e2 {n : Nat} (hn : 2 ≤ n) (M : Mat2 n) :
    matApply M (e2 n hn) = (M.b, M.d) := by
  apply Prod.ext
  · change zAdd (zMul M.a (zZero n hn)) (zMul M.b (zOne n hn)) = M.b
    rw [zMul_zero hn, zMul_one hn, zZero_add hn]
  · change zAdd (zMul M.c (zZero n hn)) (zMul M.d (zOne n hn)) = M.d
    rw [zMul_zero hn, zMul_one hn, zZero_add hn]

private lemma mat_ext_of_apply {n : Nat} (hn : 2 ≤ n) {M N : Mat2 n}
    (h : ∀ v : Vec2 n, matApply M v = matApply N v) : M = N := by
  have h1 := h (e1 n hn)
  have h2 := h (e2 n hn)
  rw [matApply_e1 hn, matApply_e1 hn] at h1
  rw [matApply_e2 hn, matApply_e2 hn] at h2
  exact mat2_ext (congrArg Prod.fst h1) (congrArg Prod.fst h2)
    (congrArg Prod.snd h1) (congrArg Prod.snd h2)

private lemma matMul_id_left {n : Nat} (hn : 2 ≤ n) (M : Mat2 n) :
    matMul (matId n hn) M = M := by
  apply mat_ext_of_apply hn
  intro v
  rw [matApply_mul, matApply_id hn]

private lemma matMul_id_right {n : Nat} (hn : 2 ≤ n) (M : Mat2 n) :
    matMul M (matId n hn) = M := by
  apply mat_ext_of_apply hn
  intro v
  rw [matApply_mul, matApply_id hn]

private lemma matMul_assoc {n : Nat} (hn : 2 ≤ n) (A B C : Mat2 n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  apply mat_ext_of_apply hn
  intro v
  rw [matApply_mul, matApply_mul, matApply_mul, matApply_mul]

private lemma fin2_cases (x : Fin 2) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private lemma fin3_cases (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

private lemma fin4_cases (x : Fin 4) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))

private lemma fin6_cases (x : Fin 6) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨
    x = ⟨3, by decide⟩ ∨ x = ⟨4, by decide⟩ ∨ x = ⟨5, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-! ## Section 2: Part 1 — Bitorsor structure, homomorphism, and conjugacy -/

private lemma vIterAdd_eq {n : Nat} (hn : 2 ≤ n) (k : Nat) (u : Vec2 n) :
    iterAdd (vZero n hn) vAdd k u =
      (⟨(k * u.1.val) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hn)⟩,
       ⟨(k * u.2.val) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hn)⟩) := by
  induction k with
  | zero =>
      apply Prod.ext
      · apply Fin.ext; change 0 = (0 * u.1.val) % n; rw [Nat.zero_mul, Nat.zero_mod]
      · apply Fin.ext; change 0 = (0 * u.2.val) % n; rw [Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
      change vAdd (iterAdd (vZero n hn) vAdd k u) u = _
      rw [ih]
      apply Prod.ext
      · apply Fin.ext; change ((k * u.1.val) % n + u.1.val) % n = ((k + 1) * u.1.val) % n
        rw [Nat.mod_add_mod, Nat.succ_mul]
      · apply Fin.ext; change ((k * u.2.val) % n + u.2.val) % n = ((k + 1) * u.2.val) % n
        rw [Nat.mod_add_mod, Nat.succ_mul]

private lemma vec_decomp {n : Nat} (hn : 2 ≤ n) (v : Vec2 n) :
    v = vAdd (iterAdd (vZero n hn) vAdd v.1.val (e1 n hn))
             (iterAdd (vZero n hn) vAdd v.2.val (e2 n hn)) := by
  rw [vIterAdd_eq hn, vIterAdd_eq hn]
  apply Prod.ext
  · apply Fin.ext
    change v.1.val = ((v.1.val * 1) % n + (v.2.val * 0) % n) % n
    rw [Nat.mul_one, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt v.1.isLt]
  · apply Fin.ext
    change v.2.val = ((v.1.val * 0) % n + (v.2.val * 1) % n) % n
    rw [Nat.mul_zero, Nat.mul_one, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt v.2.isLt]

private lemma additive_eq_matApply {n : Nat} (hn : 2 ≤ n) (f : Vec2 n → Vec2 n)
    (hf0 : f (vZero n hn) = vZero n hn)
    (hfa : ∀ u v, f (vAdd u v) = vAdd (f u) (f v)) :
    ∀ v : Vec2 n,
      f v = matApply ⟨(f (e1 n hn)).1, (f (e2 n hn)).1, (f (e1 n hn)).2, (f (e2 n hn)).2⟩ v := by
  have hiter : ∀ (k : Nat) (u : Vec2 n),
      f (iterAdd (vZero n hn) vAdd k u) = iterAdd (vZero n hn) vAdd k (f u) := by
    intro k u
    induction k with
    | zero => exact hf0
    | succ k ih =>
        change f (vAdd (iterAdd (vZero n hn) vAdd k u) u) =
          vAdd (iterAdd (vZero n hn) vAdd k (f u)) (f u)
        rw [hfa, ih]
  intro v
  have hd := vec_decomp hn v
  have hfv := congrArg f hd
  rw [hfa, hiter, hiter, vIterAdd_eq hn, vIterAdd_eq hn] at hfv
  rw [hfv]
  apply Prod.ext
  · apply Fin.ext
    change ((v.1.val * (f (e1 n hn)).1.val) % n + (v.2.val * (f (e2 n hn)).1.val) % n) % n =
      (((f (e1 n hn)).1.val * v.1.val) % n + ((f (e2 n hn)).1.val * v.2.val) % n) % n
    rw [Nat.mul_comm v.1.val, Nat.mul_comm v.2.val]
  · apply Fin.ext
    change ((v.1.val * (f (e1 n hn)).2.val) % n + (v.2.val * (f (e2 n hn)).2.val) % n) % n =
      (((f (e1 n hn)).2.val * v.1.val) % n + ((f (e2 n hn)).2.val * v.2.val) % n) % n
    rw [Nat.mul_comm v.1.val, Nat.mul_comm v.2.val]

private lemma level_symm_zero {n : Nat} {hn : 2 ≤ n} {E : TorsionGroup n}
    (α : LevelStruct n hn E) : α.toEquiv.symm E.zero = vZero n hn := by
  rw [← α.map_zero, α.toEquiv.symm_apply_apply]

private lemma level_symm_add {n : Nat} {hn : 2 ≤ n} {E : TorsionGroup n}
    (α : LevelStruct n hn E) (x y : E.Carrier) :
    α.toEquiv.symm (E.add x y) = vAdd (α.toEquiv.symm x) (α.toEquiv.symm y) := by
  have h : E.add x y = α.toEquiv (vAdd (α.toEquiv.symm x) (α.toEquiv.symm y)) := by
    rw [α.map_add, α.toEquiv.apply_symm_apply, α.toEquiv.apply_symm_apply]
  rw [h, α.toEquiv.symm_apply_apply]

private lemma levelRatio_spec {n : Nat} {hn : 2 ≤ n} {E : TorsionGroup n}
    (α₀ α₁ : LevelStruct n hn E) (v : Vec2 n) :
    α₀.toEquiv.symm (α₁.toEquiv v) = matApply (levelRatio α₀ α₁) v := by
  exact additive_eq_matApply hn (fun w => α₀.toEquiv.symm (α₁.toEquiv w))
    (by rw [α₁.map_zero, level_symm_zero])
    (fun u w => by rw [α₁.map_add, level_symm_add])
    v

private lemma part1_bitorsor :
    ∀ (n : Nat) (hn : 2 ≤ n) (E : TorsionGroup n) (α₀ α₁ : LevelStruct n hn E),
      PreCompAction α₀ (levelRatio α₀ α₁) α₁ ∧
      matMul (levelRatio α₀ α₁) (levelRatio α₁ α₀) = matId n hn ∧
      matMul (levelRatio α₁ α₀) (levelRatio α₀ α₁) = matId n hn ∧
      (∀ (M : GL2 n hn) (β : LevelStruct n hn E),
        PreCompAction α₀ M.mat β → levelRatio α₀ β = M.mat) ∧
      (∀ (g h : AutGroup E),
        modNRep α₀ (autId E) = matId n hn ∧
        modNRep α₀ (autComp g h) = matMul (modNRep α₀ g) (modNRep α₀ h)) ∧
      (∀ (M : GL2 n hn) (β : LevelStruct n hn E) (g : AutGroup E),
        PreCompAction α₀ M.mat β →
        PreCompAction (postComp g α₀) M.mat (postComp g β) ∧
        modNRep β g = matMul M.inv (matMul (modNRep α₀ g) M.mat)) := by
  intro n hn E α₀ α₁
  have hpre : PreCompAction α₀ (levelRatio α₀ α₁) α₁ := by
    intro v
    have h := congrArg α₀.toEquiv (levelRatio_spec α₀ α₁ v)
    rw [α₀.toEquiv.apply_symm_apply] at h
    exact h
  have hmul1 : matMul (levelRatio α₀ α₁) (levelRatio α₁ α₀) = matId n hn := by
    apply mat_ext_of_apply hn
    intro v
    rw [matApply_mul, ← levelRatio_spec α₁ α₀ v, ← levelRatio_spec α₀ α₁,
      α₁.toEquiv.apply_symm_apply, α₀.toEquiv.symm_apply_apply, matApply_id hn]
  have hmul2 : matMul (levelRatio α₁ α₀) (levelRatio α₀ α₁) = matId n hn := by
    apply mat_ext_of_apply hn
    intro v
    rw [matApply_mul, ← levelRatio_spec α₀ α₁ v, ← levelRatio_spec α₁ α₀,
      α₀.toEquiv.apply_symm_apply, α₁.toEquiv.symm_apply_apply, matApply_id hn]
  have huniq : ∀ (M : GL2 n hn) (β : LevelStruct n hn E),
      PreCompAction α₀ M.mat β → levelRatio α₀ β = M.mat := by
    intro M β hβ
    apply mat_ext_of_apply hn
    intro v
    rw [← levelRatio_spec α₀ β v, hβ v, α₀.toEquiv.symm_apply_apply]
  have hhom : ∀ (g h : AutGroup E),
      modNRep α₀ (autId E) = matId n hn ∧
      modNRep α₀ (autComp g h) = matMul (modNRep α₀ g) (modNRep α₀ h) := by
    intro g h
    constructor
    · apply mat_ext_of_apply hn
      intro v
      unfold modNRep
      rw [← levelRatio_spec α₀ (postComp (autId E) α₀) v, matApply_id hn]
      exact α₀.toEquiv.symm_apply_apply v
    · apply mat_ext_of_apply hn
      intro v
      unfold modNRep
      rw [matApply_mul, ← levelRatio_spec α₀ (postComp h α₀) v,
        ← levelRatio_spec α₀ (postComp g α₀), ← levelRatio_spec α₀ (postComp (autComp g h) α₀) v]
      change α₀.toEquiv.symm (g.toEquiv (h.toEquiv (α₀.toEquiv v))) =
        α₀.toEquiv.symm (g.toEquiv (α₀.toEquiv (α₀.toEquiv.symm (h.toEquiv (α₀.toEquiv v)))))
      rw [α₀.toEquiv.apply_symm_apply]
  have hconj : ∀ (M : GL2 n hn) (β : LevelStruct n hn E) (g : AutGroup E),
      PreCompAction α₀ M.mat β →
      PreCompAction (postComp g α₀) M.mat (postComp g β) ∧
      modNRep β g = matMul M.inv (matMul (modNRep α₀ g) M.mat) := by
    intro M β g hβ
    constructor
    · intro v
      change g.toEquiv (β.toEquiv v) = g.toEquiv (α₀.toEquiv (matApply M.mat v))
      rw [hβ v]
    · apply mat_ext_of_apply hn
      intro v
      unfold modNRep
      rw [← levelRatio_spec β (postComp g β) v, matApply_mul, matApply_mul,
        ← levelRatio_spec α₀ (postComp g α₀)]
      have hsymm : ∀ x : E.Carrier, β.toEquiv.symm x = matApply M.inv (α₀.toEquiv.symm x) := by
        intro x
        have hx : β.toEquiv (matApply M.inv (α₀.toEquiv.symm x)) = x := by
          rw [hβ, ← matApply_mul, M.mul_inv, matApply_id hn, α₀.toEquiv.apply_symm_apply]
        exact (congrArg β.toEquiv.symm hx.symm).trans (β.toEquiv.symm_apply_apply _)
      change β.toEquiv.symm (g.toEquiv (β.toEquiv v)) =
        matApply M.inv (α₀.toEquiv.symm (g.toEquiv (α₀.toEquiv (matApply M.mat v))))
      rw [hsymm, hβ v]
  exact ⟨hpre, hmul1, hmul2, huniq, hhom, hconj⟩

/-! ## Section 3: Part 2 — Universal inversion `[-1] ∈ μ₂` -/

private lemma level_map_neg {n : Nat} {hn : 2 ≤ n} {E : TorsionGroup n}
    (α : LevelStruct n hn E) (v : Vec2 n) :
    α.toEquiv (vNeg v) = E.neg (α.toEquiv v) := by
  have hsum : E.add (α.toEquiv (vNeg v)) (α.toEquiv v) = E.zero := by
    rw [← α.map_add]
    have hv : vAdd (vNeg v) v = vZero n hn :=
      Prod.ext (zAdd_left_neg hn v.1) (zAdd_left_neg hn v.2)
    rw [hv, α.map_zero]
  have h1 := congrArg (fun z => E.add z (E.neg (α.toEquiv v))) hsum
  rw [E.add_assoc, E.add_comm (α.toEquiv v) (E.neg (α.toEquiv v)), E.add_left_neg,
    E.add_comm (α.toEquiv (vNeg v)) E.zero, E.zero_add, E.zero_add] at h1
  exact h1

private lemma part2_inversion :
    ∀ (n : Nat) (hn : 2 ≤ n) (E : TorsionGroup n) (α₀ : LevelStruct n hn E),
      modNRep α₀ (autNeg E) = matNegId n hn ∧
      IsSL2 hn (modNRep α₀ (autNeg E)) ∧
      matMul (matNegId n hn) (matNegId n hn) = matId n hn ∧
      (modNRep α₀ (autNeg E) ≠ matId n hn ↔ 3 ≤ n) := by
  intro n hn E α₀
  have hneg : modNRep α₀ (autNeg E) = matNegId n hn := by
    apply mat_ext_of_apply hn
    intro v
    unfold modNRep
    rw [← levelRatio_spec α₀ (postComp (autNeg E) α₀) v]
    change α₀.toEquiv.symm (E.neg (α₀.toEquiv v)) = matApply (matNegId n hn) v
    rw [← level_map_neg α₀ v, α₀.toEquiv.symm_apply_apply]
    apply Prod.ext
    · change zNeg v.1 = zAdd (zMul (zNeg (zOne n hn)) v.1) (zMul (zZero n hn) v.2)
      rw [zNeg_mul hn, zOne_mul hn, zZero_mul hn, zAdd_zero hn]
    · change zNeg v.2 = zAdd (zMul (zZero n hn) v.1) (zMul (zNeg (zOne n hn)) v.2)
      rw [zZero_mul hn, zNeg_mul hn, zOne_mul hn, zZero_add hn]
  have hsl : IsSL2 hn (matNegId n hn) := by
    unfold IsSL2 matDet matNegId
    simp only [zMul_zero hn, zSub_zero hn, zNeg_mul hn, zMul_neg hn, zOne_mul hn, zNeg_zNeg hn]
  have hsq : matMul (matNegId n hn) (matNegId n hn) = matId n hn := by
    apply mat2_ext <;>
      simp only [matMul, matNegId, matId, zNeg_mul hn, zMul_neg hn, zOne_mul hn, zNeg_zNeg hn,
        zZero_mul hn, zNeg_zero hn, zAdd_zero hn, zZero_add hn]
  have hfaith : matNegId n hn ≠ matId n hn ↔ 3 ≤ n := by
    constructor
    · intro hne
      apply (zNeg_one_ne_one_iff hn).mp
      intro h1
      apply hne
      unfold matNegId matId
      rw [h1]
    · intro h3 heq
      have ha : zNeg (zOne n hn) = zOne n hn := congrArg Mat2.a heq
      exact (zNeg_one_ne_one_iff hn).mpr h3 ha
  rw [hneg]
  exact ⟨rfl, hsl, hsq, hfaith⟩

/-! ## Section 4: Part 3 — Explicit tame CM representations `μ₄` and `μ₆` -/

private lemma modNRep_autPow {n : Nat} {hn : 2 ≤ n} {E : TorsionGroup n}
    (α₀ : LevelStruct n hn E) (g : AutGroup E) :
    ∀ k : Nat, modNRep α₀ (autPow g k) = matPow n hn (modNRep α₀ g) k
  | 0 => ((part1_bitorsor n hn E α₀ α₀).2.2.2.2.1 g g).1
  | k + 1 => by
      change modNRep α₀ (autComp (autPow g k) g) =
        matMul (matPow n hn (modNRep α₀ g) k) (modNRep α₀ g)
      rw [((part1_bitorsor n hn E α₀ α₀).2.2.2.2.1 (autPow g k) g).2, modNRep_autPow α₀ g k]

private lemma matPow_j4_2 {n : Nat} (hn : 2 ≤ n) :
    matPow n hn (matJ4 n hn) 2 = matNegId n hn := by
  change matMul (matMul (matId n hn) (matJ4 n hn)) (matJ4 n hn) = matNegId n hn
  rw [matMul_id_left hn]
  apply mat2_ext <;>
    simp only [matMul, matJ4, matNegId, zZero_mul hn, zMul_zero hn, zMul_one hn, zOne_mul hn,
      zZero_add hn, zAdd_zero hn]

private lemma matPow_j4_3 {n : Nat} (hn : 2 ≤ n) :
    matPow n hn (matJ4 n hn) 3 = ⟨zZero n hn, zOne n hn, zNeg (zOne n hn), zZero n hn⟩ := by
  change matMul (matPow n hn (matJ4 n hn) 2) (matJ4 n hn) = _
  rw [matPow_j4_2 hn]
  apply mat2_ext <;>
    simp only [matMul, matNegId, matJ4, zZero_mul hn, zMul_zero hn, zMul_one hn, zNeg_mul hn,
      zMul_neg hn, zNeg_zNeg hn, zZero_add hn, zAdd_zero hn]

private lemma matPow_j4_4 {n : Nat} (hn : 2 ≤ n) :
    matPow n hn (matJ4 n hn) 4 = matId n hn := by
  change matMul (matPow n hn (matJ4 n hn) 3) (matJ4 n hn) = matId n hn
  rw [matPow_j4_3 hn]
  apply mat2_ext <;>
    simp only [matMul, matJ4, matId, zZero_mul hn, zMul_zero hn, zOne_mul hn,
      zNeg_mul hn, zNeg_zNeg hn, zZero_add hn, zAdd_zero hn]

private lemma matPow_j6_2 {n : Nat} (hn : 2 ≤ n) :
    matPow n hn (matJ6 n hn) 2 = ⟨zNeg (zOne n hn), zOne n hn, zNeg (zOne n hn), zZero n hn⟩ := by
  change matMul (matMul (matId n hn) (matJ6 n hn)) (matJ6 n hn) = _
  rw [matMul_id_left hn]
  apply mat2_ext <;>
    simp only [matMul, matJ6, zZero_mul hn, zMul_zero hn, zOne_mul hn, zMul_one hn,
      zZero_add hn, zAdd_left_neg hn]

private lemma matPow_j6_3 {n : Nat} (hn : 2 ≤ n) :
    matPow n hn (matJ6 n hn) 3 = matNegId n hn := by
  change matMul (matPow n hn (matJ6 n hn) 2) (matJ6 n hn) = matNegId n hn
  rw [matPow_j6_2 hn]
  apply mat2_ext <;>
    simp only [matMul, matJ6, matNegId, zZero_mul hn, zMul_zero hn, zOne_mul hn, zMul_one hn,
      zZero_add hn, zAdd_zero hn, zAdd_left_neg hn]

private lemma matPow_j6_4 {n : Nat} (hn : 2 ≤ n) :
    matPow n hn (matJ6 n hn) 4 = ⟨zZero n hn, zNeg (zOne n hn), zOne n hn, zNeg (zOne n hn)⟩ := by
  change matMul (matPow n hn (matJ6 n hn) 3) (matJ6 n hn) = _
  rw [matPow_j6_3 hn]
  apply mat2_ext <;>
    simp only [matMul, matNegId, matJ6, zZero_mul hn, zMul_zero hn, zMul_one hn, zNeg_mul hn,
      zMul_neg hn, zNeg_zNeg hn, zZero_add hn, zAdd_zero hn]

private lemma matPow_j6_5 {n : Nat} (hn : 2 ≤ n) :
    matPow n hn (matJ6 n hn) 5 = ⟨zOne n hn, zNeg (zOne n hn), zOne n hn, zZero n hn⟩ := by
  change matMul (matPow n hn (matJ6 n hn) 4) (matJ6 n hn) = _
  rw [matPow_j6_4 hn]
  apply mat2_ext <;>
    simp only [matMul, matJ6, zZero_mul hn, zMul_zero hn, zOne_mul hn, zMul_one hn, zNeg_mul hn,
      zNeg_zNeg hn, zZero_add hn, zAdd_right_neg hn]

private lemma matPow_j6_6 {n : Nat} (hn : 2 ≤ n) :
    matPow n hn (matJ6 n hn) 6 = matId n hn := by
  change matMul (matPow n hn (matJ6 n hn) 5) (matJ6 n hn) = matId n hn
  rw [matPow_j6_5 hn]
  apply mat2_ext <;>
    simp only [matMul, matJ6, matId, zZero_mul hn, zMul_zero hn, zOne_mul hn, zMul_one hn,
      zNeg_mul hn, zNeg_zNeg hn, zZero_add hn, zAdd_zero hn, zAdd_right_neg hn]

private lemma j4_inj_of_ge3 {n : Nat} (hn : 2 ≤ n) (h3 : 3 ≤ n) :
    ∀ a b : Fin 4, matPow n hn (matJ4 n hn) a.val = matPow n hn (matJ4 n hn) b.val → a = b := by
  have h01 := zZero_ne_one hn
  have h0m := zZero_ne_neg_one hn
  have hm1 := (zNeg_one_ne_one_iff hn).mpr h3
  have p0 : matPow n hn (matJ4 n hn) 0 = matId n hn := rfl
  have p1 : matPow n hn (matJ4 n hn) 1 = matJ4 n hn := matMul_id_left hn _
  have p2 := matPow_j4_2 hn
  have p3 := matPow_j4_3 hn
  intro a b hab
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases b with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (rw [p0, p1] at hab; exact absurd (congrArg Mat2.a hab).symm h01)
    | (rw [p0, p2] at hab; exact absurd (congrArg Mat2.a hab).symm hm1)
    | (rw [p0, p3] at hab; exact absurd (congrArg Mat2.a hab).symm h01)
    | (rw [p1, p0] at hab; exact absurd (congrArg Mat2.a hab) h01)
    | (rw [p1, p2] at hab; exact absurd (congrArg Mat2.a hab) h0m)
    | (rw [p1, p3] at hab; exact absurd (congrArg Mat2.b hab) hm1)
    | (rw [p2, p0] at hab; exact absurd (congrArg Mat2.a hab) hm1)
    | (rw [p2, p1] at hab; exact absurd (congrArg Mat2.a hab).symm h0m)
    | (rw [p2, p3] at hab; exact absurd (congrArg Mat2.a hab).symm h0m)
    | (rw [p3, p0] at hab; exact absurd (congrArg Mat2.a hab) h01)
    | (rw [p3, p1] at hab; exact absurd (congrArg Mat2.b hab).symm hm1)
    | (rw [p3, p2] at hab; exact absurd (congrArg Mat2.a hab) h0m)

private lemma j6_inj_of_ge3 {n : Nat} (hn : 2 ≤ n) (h3 : 3 ≤ n) :
    ∀ a b : Fin 6, matPow n hn (matJ6 n hn) a.val = matPow n hn (matJ6 n hn) b.val → a = b := by
  have h01 := zZero_ne_one hn
  have h0m := zZero_ne_neg_one hn
  have hm1 := (zNeg_one_ne_one_iff hn).mpr h3
  have p0 : matPow n hn (matJ6 n hn) 0 = matId n hn := rfl
  have p1 : matPow n hn (matJ6 n hn) 1 = matJ6 n hn := matMul_id_left hn _
  have p2 := matPow_j6_2 hn
  have p3 := matPow_j6_3 hn
  have p4 := matPow_j6_4 hn
  have p5 := matPow_j6_5 hn
  intro a b hab
  rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases b with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (rw [p0, p1] at hab; exact absurd (congrArg Mat2.a hab).symm h01)
    | (rw [p0, p2] at hab; exact absurd (congrArg Mat2.a hab).symm hm1)
    | (rw [p0, p3] at hab; exact absurd (congrArg Mat2.a hab).symm hm1)
    | (rw [p0, p4] at hab; exact absurd (congrArg Mat2.a hab).symm h01)
    | (rw [p0, p5] at hab; exact absurd (congrArg Mat2.d hab).symm h01)
    | (rw [p1, p0] at hab; exact absurd (congrArg Mat2.a hab) h01)
    | (rw [p1, p2] at hab; exact absurd (congrArg Mat2.a hab) h0m)
    | (rw [p1, p3] at hab; exact absurd (congrArg Mat2.a hab) h0m)
    | (rw [p1, p4] at hab; exact absurd (congrArg Mat2.b hab).symm hm1)
    | (rw [p1, p5] at hab; exact absurd (congrArg Mat2.a hab) h01)
    | (rw [p2, p0] at hab; exact absurd (congrArg Mat2.a hab) hm1)
    | (rw [p2, p1] at hab; exact absurd (congrArg Mat2.a hab).symm h0m)
    | (rw [p2, p3] at hab; exact absurd (congrArg Mat2.d hab) h0m)
    | (rw [p2, p4] at hab; exact absurd (congrArg Mat2.a hab).symm h0m)
    | (rw [p2, p5] at hab; exact absurd (congrArg Mat2.a hab) hm1)
    | (rw [p3, p0] at hab; exact absurd (congrArg Mat2.a hab) hm1)
    | (rw [p3, p1] at hab; exact absurd (congrArg Mat2.a hab).symm h0m)
    | (rw [p3, p2] at hab; exact absurd (congrArg Mat2.d hab).symm h0m)
    | (rw [p3, p4] at hab; exact absurd (congrArg Mat2.a hab).symm h0m)
    | (rw [p3, p5] at hab; exact absurd (congrArg Mat2.a hab) hm1)
    | (rw [p4, p0] at hab; exact absurd (congrArg Mat2.a hab) h01)
    | (rw [p4, p1] at hab; exact absurd (congrArg Mat2.b hab) hm1)
    | (rw [p4, p2] at hab; exact absurd (congrArg Mat2.a hab) h0m)
    | (rw [p4, p3] at hab; exact absurd (congrArg Mat2.a hab) h0m)
    | (rw [p4, p5] at hab; exact absurd (congrArg Mat2.a hab) h01)
    | (rw [p5, p0] at hab; exact absurd (congrArg Mat2.d hab) h01)
    | (rw [p5, p1] at hab; exact absurd (congrArg Mat2.a hab).symm h01)
    | (rw [p5, p2] at hab; exact absurd (congrArg Mat2.a hab).symm hm1)
    | (rw [p5, p3] at hab; exact absurd (congrArg Mat2.a hab).symm hm1)
    | (rw [p5, p4] at hab; exact absurd (congrArg Mat2.a hab).symm h01)

private lemma part3_tame_cm :
    ∀ (n : Nat) (hn : 2 ≤ n),
      modNRep (stdLevel n hn) (autJ4 n hn) = matJ4 n hn ∧
      IsSL2 hn (matJ4 n hn) ∧
      matTr (matJ4 n hn) = zZero n hn ∧
      matPow n hn (matJ4 n hn) 2 = matNegId n hn ∧
      matPow n hn (matJ4 n hn) 4 = matId n hn ∧
      ((∀ a b : Fin 4,
          modNRep (stdLevel n hn) (autPow (autJ4 n hn) a.val) =
          modNRep (stdLevel n hn) (autPow (autJ4 n hn) b.val) → a = b) ↔ 3 ≤ n) ∧
      modNRep (stdLevel n hn) (autJ6 n hn) = matJ6 n hn ∧
      IsSL2 hn (matJ6 n hn) ∧
      matTr (matJ6 n hn) = zOne n hn ∧
      matPow n hn (matJ6 n hn) 3 = matNegId n hn ∧
      matPow n hn (matJ6 n hn) 6 = matId n hn ∧
      ((∀ a b : Fin 6,
          modNRep (stdLevel n hn) (autPow (autJ6 n hn) a.val) =
          modNRep (stdLevel n hn) (autPow (autJ6 n hn) b.val) → a = b) ↔ 3 ≤ n) := by
  intro n hn
  have hrep4 : modNRep (stdLevel n hn) (autJ4 n hn) = matJ4 n hn := by
    apply mat2_ext
    · exact zNeg_zero hn
    · rfl
    · rfl
    · rfl
  have hsl4 : IsSL2 hn (matJ4 n hn) := by
    unfold IsSL2 matDet matJ4 zSub
    simp only [zZero_mul hn, zMul_one hn, zNeg_zNeg hn, zZero_add hn]
  have htr4 : matTr (matJ4 n hn) = zZero n hn := by
    unfold matTr matJ4
    exact zZero_add hn _
  have hrep6 : modNRep (stdLevel n hn) (autJ6 n hn) = matJ6 n hn := by
    apply mat2_ext
    · rfl
    · rfl
    · change zAdd (zNeg (zOne n hn)) (zZero n hn) = zNeg (zOne n hn)
      exact zAdd_zero hn _
    · change zAdd (zNeg (zZero n hn)) (zOne n hn) = zOne n hn
      rw [zNeg_zero hn, zZero_add hn]
  have hsl6 : IsSL2 hn (matJ6 n hn) := by
    unfold IsSL2 matDet matJ6 zSub
    simp only [zZero_mul hn, zOne_mul hn, zNeg_zNeg hn, zZero_add hn]
  have htr6 : matTr (matJ6 n hn) = zOne n hn := by
    unfold matTr matJ6
    exact zZero_add hn _
  have hfaith4 : (∀ a b : Fin 4,
      modNRep (stdLevel n hn) (autPow (autJ4 n hn) a.val) =
      modNRep (stdLevel n hn) (autPow (autJ4 n hn) b.val) → a = b) ↔ 3 ≤ n := by
    constructor
    · intro hinj
      match n with
      | 2 =>
          have h02 : modNRep (stdLevel 2 hn) (autPow (autJ4 2 hn) 0) =
              modNRep (stdLevel 2 hn) (autPow (autJ4 2 hn) 2) := by
            rw [modNRep_autPow, modNRep_autPow, hrep4, matPow_j4_2 hn]
            have h1 : zOne 2 hn = zNeg (zOne 2 hn) := Fin.ext (by change 1 = (2 - 1) % 2; decide)
            exact mat2_ext h1 rfl rfl h1
          have hcontra := hinj ⟨0, by decide⟩ ⟨2, by decide⟩ h02
          exact absurd (congrArg Fin.val hcontra) (by decide)
      | n + 3 => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
    · intro h3 a b hab
      rw [modNRep_autPow, modNRep_autPow, hrep4] at hab
      exact j4_inj_of_ge3 hn h3 a b hab
  have hfaith6 : (∀ a b : Fin 6,
      modNRep (stdLevel n hn) (autPow (autJ6 n hn) a.val) =
      modNRep (stdLevel n hn) (autPow (autJ6 n hn) b.val) → a = b) ↔ 3 ≤ n := by
    constructor
    · intro hinj
      match n with
      | 2 =>
          have h03 : modNRep (stdLevel 2 hn) (autPow (autJ6 2 hn) 0) =
              modNRep (stdLevel 2 hn) (autPow (autJ6 2 hn) 3) := by
            rw [modNRep_autPow, modNRep_autPow, hrep6, matPow_j6_3 hn]
            have h1 : zOne 2 hn = zNeg (zOne 2 hn) := Fin.ext (by change 1 = (2 - 1) % 2; decide)
            exact mat2_ext h1 rfl rfl h1
          have hcontra := hinj ⟨0, by decide⟩ ⟨3, by decide⟩ h03
          exact absurd (congrArg Fin.val hcontra) (by decide)
      | n + 3 => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
    · intro h3 a b hab
      rw [modNRep_autPow, modNRep_autPow, hrep6] at hab
      exact j6_inj_of_ge3 hn h3 a b hab
  exact ⟨hrep4, hsl4, htr4, matPow_j4_2 hn, matPow_j4_4 hn, hfaith4,
         hrep6, hsl6, htr6, matPow_j6_3 hn, matPow_j6_6 hn, hfaith6⟩

/-! ## Section 5: Part 4 — Wild `p = 3, n = 2` (`Dic₃ ↠ GL₂(ℤ/2ℤ)`, kernel `{±1}`) -/

private def matDicS : Mat2 2 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private def matDicT : Mat2 2 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩

private def rho2Fast (g : Dic3) : Mat2 2 :=
  matMul (matPow 2 (by decide) matDicS g.1.val) (matPow 2 (by decide) matDicT g.2.val)

private lemma rho2_eq (g : Dic3) :
    modNRep (stdLevel 2 (by decide)) (dicAut g) = rho2Fast g := by
  unfold dicAut rho2Fast
  rw [((part1_bitorsor 2 (by decide) (stdTorsion 2 (by decide))
    (stdLevel 2 (by decide)) (stdLevel 2 (by decide))).2.2.2.2.1 _ _).2,
    modNRep_autPow, modNRep_autPow]
  have hs : modNRep (stdLevel 2 (by decide)) autDicS = matDicS := rfl
  have ht : modNRep (stdLevel 2 (by decide)) autDicT = matDicT := rfl
  rw [hs, ht]

private lemma rho2Fast_mul (g h : Dic3) :
    rho2Fast (dicMul g h) = matMul (rho2Fast g) (rho2Fast h) := by
  have hT2 : matPow 2 (by decide) matDicT 2 = matId 2 (by decide) := rfl
  have hTS : ∀ a : Fin 3,
      matMul matDicT (matPow 2 (by decide) matDicS a.val) =
      matMul (matPow 2 (by decide) matDicS (zNeg a).val) matDicT := by
    intro a
    rcases fin3_cases a with rfl | rfl | rfl <;> rfl
  have hpowS_add : ∀ a b : Fin 3,
      matPow 2 (by decide) matDicS (zAdd a b).val =
      matMul (matPow 2 (by decide) matDicS a.val) (matPow 2 (by decide) matDicS b.val) := by
    intro a b
    rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl <;> rfl
  have hpowT_add : ∀ b1 b2 : Fin 4,
      matPow 2 (by decide) matDicT (zAdd b1 b2).val =
      matMul (matPow 2 (by decide) matDicT b1.val) (matPow 2 (by decide) matDicT b2.val) := by
    intro b1 b2
    rcases fin4_cases b1 with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases b2 with rfl | rfl | rfl | rfl <;> rfl
  have hcommT : ∀ (b : Fin 4) (a : Fin 3),
      matMul (matPow 2 (by decide) matDicT b.val) (matPow 2 (by decide) matDicS a.val) =
      matMul (matPow 2 (by decide) matDicS (if b.val % 2 = 0 then a else zNeg a).val)
             (matPow 2 (by decide) matDicT b.val) := by
    intro b a
    rcases fin4_cases b with rfl | rfl | rfl | rfl
    · change matMul (matId 2 (by decide)) _ = matMul _ (matId 2 (by decide))
      rw [matMul_id_left (by decide), matMul_id_right (by decide)]
      rfl
    · change matMul (matMul (matId 2 (by decide)) matDicT) _ =
        matMul _ (matMul (matId 2 (by decide)) matDicT)
      rw [matMul_id_left (by decide)]
      exact hTS a
    · change matMul (matPow 2 (by decide) matDicT 2) _ =
        matMul _ (matPow 2 (by decide) matDicT 2)
      rw [hT2, matMul_id_left (by decide), matMul_id_right (by decide)]
      rfl
    · have hT3 : matPow 2 (by decide) matDicT 3 = matDicT := rfl
      change matMul (matPow 2 (by decide) matDicT 3) _ =
        matMul _ (matPow 2 (by decide) matDicT 3)
      rw [hT3]
      exact hTS a
  unfold rho2Fast dicMul
  dsimp only
  rw [hpowS_add, hpowT_add, matMul_assoc (by decide),
    ← matMul_assoc (by decide) (matPow 2 (by decide) matDicS (if g.2.val % 2 = 0 then h.1 else zNeg h.1).val),
    ← hcommT, matMul_assoc (by decide), ← matMul_assoc (by decide)]

private lemma mat2_singular_no_inv (M : Mat2 2) (hdet : matDet M = zZero 2 (by decide)) :
    ∀ N : Mat2 2, matMul M N ≠ matId 2 (by decide) := by
  intro N hmul
  rcases M with ⟨a, b, c, d⟩
  rcases N with ⟨e, f, g, h⟩
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl
  all_goals first
    | exact absurd (congrArg Fin.val hdet) (by decide)
    | (rcases fin2_cases e with rfl | rfl <;> rcases fin2_cases f with rfl | rfl <;>
        rcases fin2_cases g with rfl | rfl <;> rcases fin2_cases h with rfl | rfl <;>
        exact absurd hmul (by decide))

private lemma part4_wild_p3 :
    let ρ₂ : Dic3 → Mat2 2 := fun g => modNRep (stdLevel 2 (by decide)) (dicAut g)
    (∀ g h : Dic3, ρ₂ (dicMul g h) = matMul (ρ₂ g) (ρ₂ h)) ∧
    (∀ M : GL2 2 (by decide), ∃ g : Dic3, ρ₂ g = M.mat) ∧
    (∀ g : Dic3, ρ₂ g = matId 2 (by decide) ↔
      g = (⟨0, by decide⟩, ⟨0, by decide⟩) ∨ g = (⟨0, by decide⟩, ⟨2, by decide⟩)) := by
  dsimp only
  have heq : ∀ g : Dic3, modNRep (stdLevel 2 (by decide)) (dicAut g) = rho2Fast g := rho2_eq
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    rw [heq, heq, heq]
    exact rho2Fast_mul g h
  · intro M
    rcases M with ⟨⟨a, b, c, d⟩, inv, mul_inv, _⟩
    dsimp only
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
    · exact ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by rw [heq]; rfl⟩
    · exact ⟨(⟨1, by decide⟩, ⟨0, by decide⟩), by rw [heq]; rfl⟩
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
    · exact ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), by rw [heq]; rfl⟩
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
    · exact ⟨(⟨1, by decide⟩, ⟨1, by decide⟩), by rw [heq]; rfl⟩
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
    · exact ⟨(⟨2, by decide⟩, ⟨1, by decide⟩), by rw [heq]; rfl⟩
    · exact ⟨(⟨2, by decide⟩, ⟨0, by decide⟩), by rw [heq]; rfl⟩
    · exact absurd mul_inv (mat2_singular_no_inv _ rfl inv)
  · intro ⟨a, b⟩
    rw [heq]
    constructor
    · intro h
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin4_cases b with rfl | rfl | rfl | rfl
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact absurd h (by decide)
    · rintro (h | h) <;> rw [h] <;> rfl

/-! ## Section 6: Part 5 — Wild `p = 2, n = 3` (`BinTet ≃* SL₂(ℤ/3ℤ) < GL₂(ℤ/3ℤ)`) -/

private def matBtT : Mat2 3 := ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩

private def q8Mat : Q8 → Mat2 3
  | .p1 => ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩
  | .m1 => ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩⟩
  | .pi => ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
  | .mi => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩⟩
  | .pj => ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩
  | .mj => ⟨⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩⟩
  | .pk => ⟨⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
  | .mk => ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩⟩

private def rho3Fast (g : BinTet) : Mat2 3 :=
  matMul (q8Mat g.1) (matPow 3 (by decide) matBtT g.2.val)

private lemma rho3_eq (g : BinTet) :
    modNRep (stdLevel 3 (by decide)) (btAut g) = rho3Fast g := by
  unfold btAut rho3Fast
  rw [((part1_bitorsor 3 (by decide) (stdTorsion 3 (by decide))
    (stdLevel 3 (by decide)) (stdLevel 3 (by decide))).2.2.2.2.1 _ _).2,
    modNRep_autPow]
  have ht : modNRep (stdLevel 3 (by decide)) autBtT = matBtT := rfl
  have hq : modNRep (stdLevel 3 (by decide)) (q8Aut g.1) = q8Mat g.1 := by
    cases g.1 <;> rfl
  rw [ht, hq]

private lemma rho3Fast_mul (g h : BinTet) :
    rho3Fast (btMul g h) = matMul (rho3Fast g) (rho3Fast h) := by
  have hq8_mul : ∀ x y : Q8, q8Mat (q8Mul x y) = matMul (q8Mat x) (q8Mat y) := by
    intro x y
    cases x <;> cases y <;> rfl
  have ht_conj : ∀ x : Q8, matMul matBtT (q8Mat x) = matMul (q8Mat (q8Cycle x)) matBtT := by
    intro x
    cases x <;> rfl
  have ht_act : ∀ (r : Fin 3) (x : Q8),
      matMul (matPow 3 (by decide) matBtT r.val) (q8Mat x) =
      matMul (q8Mat (q8Act r x)) (matPow 3 (by decide) matBtT r.val) := by
    intro r x
    rcases fin3_cases r with rfl | rfl | rfl
    · change matMul (matId 3 (by decide)) (q8Mat x) = matMul (q8Mat x) (matId 3 (by decide))
      rw [matMul_id_left (by decide), matMul_id_right (by decide)]
    · change matMul (matMul (matId 3 (by decide)) matBtT) (q8Mat x) =
        matMul (q8Mat (q8Cycle x)) (matMul (matId 3 (by decide)) matBtT)
      rw [matMul_id_left (by decide)]
      exact ht_conj x
    · have hT2 : matPow 3 (by decide) matBtT 2 = matMul matBtT matBtT := by
        change matMul (matMul (matId 3 (by decide)) matBtT) matBtT = _
        rw [matMul_id_left (by decide)]
      change matMul (matPow 3 (by decide) matBtT 2) (q8Mat x) =
        matMul (q8Mat (q8Cycle (q8Cycle x))) (matPow 3 (by decide) matBtT 2)
      rw [hT2, matMul_assoc (by decide), ht_conj x, ← matMul_assoc (by decide),
        ht_conj (q8Cycle x), matMul_assoc (by decide)]
  have hpowT_add : ∀ r1 r2 : Fin 3,
      matPow 3 (by decide) matBtT (zAdd r1 r2).val =
      matMul (matPow 3 (by decide) matBtT r1.val) (matPow 3 (by decide) matBtT r2.val) := by
    intro r1 r2
    rcases fin3_cases r1 with rfl | rfl | rfl <;>
      rcases fin3_cases r2 with rfl | rfl | rfl <;> rfl
  unfold rho3Fast btMul
  dsimp only
  rw [hq8_mul, hpowT_add, matMul_assoc (by decide),
    ← matMul_assoc (by decide) (q8Mat (q8Act g.2 h.1)),
    ← ht_act, matMul_assoc (by decide), ← matMul_assoc (by decide)]

private def sl2ToBinTet (M : Mat2 3) : BinTet :=
  match M.a.val, M.b.val, M.c.val, M.d.val with
  | 0, 1, 2, 0 => (.mi, ⟨0, by decide⟩)
  | 0, 1, 2, 1 => (.mi, ⟨2, by decide⟩)
  | 0, 1, 2, 2 => (.mi, ⟨1, by decide⟩)
  | 0, 2, 1, 0 => (.pi, ⟨0, by decide⟩)
  | 0, 2, 1, 1 => (.pi, ⟨1, by decide⟩)
  | 0, 2, 1, 2 => (.pi, ⟨2, by decide⟩)
  | 1, 0, 0, 1 => (.p1, ⟨0, by decide⟩)
  | 1, 0, 1, 1 => (.pj, ⟨2, by decide⟩)
  | 1, 0, 2, 1 => (.mk, ⟨1, by decide⟩)
  | 1, 1, 0, 1 => (.p1, ⟨1, by decide⟩)
  | 1, 1, 1, 2 => (.pj, ⟨0, by decide⟩)
  | 1, 1, 2, 0 => (.mk, ⟨2, by decide⟩)
  | 1, 2, 0, 1 => (.p1, ⟨2, by decide⟩)
  | 1, 2, 1, 0 => (.pj, ⟨1, by decide⟩)
  | 1, 2, 2, 2 => (.mk, ⟨0, by decide⟩)
  | 2, 0, 0, 2 => (.m1, ⟨0, by decide⟩)
  | 2, 0, 1, 2 => (.pk, ⟨1, by decide⟩)
  | 2, 0, 2, 2 => (.mj, ⟨2, by decide⟩)
  | 2, 1, 0, 2 => (.m1, ⟨2, by decide⟩)
  | 2, 1, 1, 1 => (.pk, ⟨0, by decide⟩)
  | 2, 1, 2, 0 => (.mj, ⟨1, by decide⟩)
  | 2, 2, 0, 2 => (.m1, ⟨1, by decide⟩)
  | 2, 2, 1, 0 => (.pk, ⟨2, by decide⟩)
  | 2, 2, 2, 1 => (.mj, ⟨0, by decide⟩)
  | _, _, _, _ => btOne

private lemma sl2ToBinTet_rho3Fast (g : BinTet) : sl2ToBinTet (rho3Fast g) = g := by
  rcases g with ⟨q, r⟩
  cases q <;> rcases fin3_cases r with rfl | rfl | rfl <;> rfl

private lemma rho3Fast_sl2ToBinTet (M : Mat2 3) (hdet : IsSL2 (by decide) M) :
    rho3Fast (sl2ToBinTet M) = M := by
  rcases M with ⟨a, b, c, d⟩
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;>
    rcases fin3_cases d with rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd (congrArg Fin.val hdet) (by decide)

private lemma part5_wild_p2 :
    let ρ₃ : BinTet → Mat2 3 := fun g => modNRep (stdLevel 3 (by decide)) (btAut g)
    (∀ g h : BinTet, ρ₃ (btMul g h) = matMul (ρ₃ g) (ρ₃ h)) ∧
    (∀ g : BinTet, IsSL2 (by decide) (ρ₃ g)) ∧
    (∀ g h : BinTet, ρ₃ g = ρ₃ h → g = h) ∧
    (∀ M : Mat2 3, IsSL2 (by decide) M → ∃ g : BinTet, ρ₃ g = M) ∧
    (∃ M : GL2 3 (by decide), ∀ g : BinTet, ρ₃ g ≠ M.mat) := by
  dsimp only
  have heq : ∀ g : BinTet, modNRep (stdLevel 3 (by decide)) (btAut g) = rho3Fast g := rho3_eq
  have hsl : ∀ g : BinTet, IsSL2 (by decide) (rho3Fast g) := by
    intro ⟨q, r⟩
    cases q <;> rcases fin3_cases r with rfl | rfl | rfl <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [heq, heq, heq]
    exact rho3Fast_mul g h
  · intro g
    rw [heq]
    exact hsl g
  · intro g h hgh
    rw [heq, heq] at hgh
    have h1 := congrArg sl2ToBinTet hgh
    rw [sl2ToBinTet_rho3Fast, sl2ToBinTet_rho3Fast] at h1
    exact h1
  · intro M hdet
    exact ⟨sl2ToBinTet M, by rw [heq]; exact rho3Fast_sl2ToBinTet M hdet⟩
  · let diag12 : Mat2 3 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩⟩
    refine ⟨⟨diag12, diag12, by decide, by decide⟩, ?_⟩
    intro g hg
    rw [heq] at hg
    have hdet := hsl g
    rw [hg] at hdet
    exact absurd (congrArg Fin.val hdet) (by decide)

/-! ## Section 7: Final assembly -/

private theorem main_proved : type_of% @OMA.S_mo_87539.main :=
  ⟨part1_bitorsor, part2_inversion, part3_tame_cm, part4_wild_p3, part5_wild_p2⟩

end OMA.P_mo_87539

theorem OMA.solution : type_of% @OMA.S_mo_87539.main :=
  OMA.P_mo_87539.main_proved
