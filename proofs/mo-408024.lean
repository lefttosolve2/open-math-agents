import OMAStatements.S_mo_408024

/-!
# A universally nonmeasurable subset of the unit cube

Question 2 of https://mathoverflow.net/questions/408024.
Credit: @grp06 for the finite-family encoding and its application.

Two full marker cubes allow the measure algebra to recover each member of a finite
family from a single set. Restriction to a positive-mass grid cube and rescaling
then produce a common invariant probability for that family. Inside the unit cube,
a paradoxical solid ball and a grid cube of positive mass give a finite obstruction.

The solid-ball theorem below is adapted from Arthur Tilley, with a contribution
acknowledged to Li Xuanji in the fixed-point lemma. Source revision
https://github.com/aetilley/banach-tarski/tree/a920deea0a3f3207049f8201fc1e7a0bb8cf4c93
under Apache License 2.0 (full text below). The seven source modules have been
combined and modified for the pinned Lean and Mathlib versions.
-/

-- Adapted from BanachTarski/Common.lean.
namespace TilleyBT
/-- Defs used throughout. -/

-- -- Misc
def f {X : Type*} {G : Type*} [Group G] [MulAction G X] (g : G) : X → X := fun x : X ↦ g • x

lemma fcomp {X : Type*} {G : Type*} [Group G] [MulAction G X] (g h : G) :
(fun x : X ↦ (g * h) • x) = (fun x : X ↦ g • x) ∘ (fun x : X ↦ h • x) := by
  simp [mul_smul g h]
  rfl

lemma finj {X : Type*} {G : Type*} [Group G] [MulAction G X] (g : G) :
Function.Injective (fun x ↦ g • x : X → X) := by
  intro a b eq
  simp at eq
  exact eq


-- -- Free Group Defs
abbrev FG2 := FreeGroup (Fin 2)
def σchar := (0: Fin 2)
def τchar := (1: Fin 2)
lemma σ_def : σchar = (0: Fin 2) := rfl
lemma τ_def : τchar = (1: Fin 2) := rfl
abbrev σ := FreeGroup.of (σchar)
abbrev τ := FreeGroup.of (τchar)

-- The type of element of FreeGroup.toWord
abbrev chartype := Fin 2 × Bool

instance finite_chartype : Finite chartype := inferInstance

instance countable_chartype : Countable chartype := by apply Finite.to_countable

instance countable_of_fg2 : Countable FG2 := by
  have lists_countable: Countable (List chartype) := _root_.List.countable
  obtain ⟨lists_to_nat, lists_to_nat_is_inj⟩ :=
    (countable_iff_exists_injective (List chartype)).mp lists_countable
  apply (countable_iff_exists_injective FG2).mpr
  let foo: FG2 → ℕ := lists_to_nat ∘ FreeGroup.toWord
  use foo
  exact Function.Injective.comp lists_to_nat_is_inj FreeGroup.toWord_injective

lemma wopts : ∀ w : chartype,
(w= (0, true) ∨ w = (0, false) ∨ w = (1, true) ∨ w = (1, false)) := by
  intro ⟨w1, w2⟩
  fin_cases w1, w2
  · left; simp
  · right; left; simp
  · right; right; left; simp
  · right; right; right; simp

lemma split2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases (em (i=0)) with yes | no
  · exact Or.inl yes
  · exact Or.inr (Fin.eq_one_of_ne_zero i no)

-- -- Central Geometric Defs.
abbrev MAT := Matrix (Fin 3) (Fin 3) ℝ
abbrev R3_raw := (Fin 3) → ℝ
abbrev R3 :=  EuclideanSpace ℝ (Fin 3)
def to_R3 (v : R3_raw) : R3 := WithLp.toLp 2 v

def origin := (0: R3)
def S2 : Set R3 := Metric.sphere (0: R3) 1
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

-- Useful Properties and instances
lemma so3_invs_coe : ∀ g : SO3, (g.val)⁻¹ = g⁻¹.val := by
  intro g
  apply Matrix.inv_eq_left_inv
  rw [←MulMemClass.coe_mul]
  simp

lemma unitary_invs_coe : ∀ g : Matrix.orthogonalGroup (Fin 3) ℝ , (g.val)⁻¹ = g⁻¹.val := by
  intro g
  apply Matrix.inv_eq_left_inv
  rw [←MulMemClass.coe_mul]
  simp

instance so3_has_inv (g : SO3) : Invertible (g : MAT) := by
  have g_special := g.property
  simp only [SO3] at g_special
  rw [Matrix.mem_specialOrthogonalGroup_iff] at g_special
  rw [Matrix.mem_orthogonalGroup_iff] at g_special
  exact invertibleOfRightInverse g.val g.val.transpose g_special.left

lemma so3_closed_under_inverse (g : MAT) : g ∈ SO3 → g⁻¹ ∈ SO3 := by
  intro lhs
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  rw [Matrix.mem_orthogonalGroup_iff]
  have a_tr:_:= Matrix.mem_specialOrthogonalGroup_iff.mp lhs
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff] at a_tr
    have part :_:= congrArg (fun x ↦ g⁻¹ *x) a_tr.left
    simp at part
    rw [←mul_assoc] at part
    have invg : _:= so3_has_inv ⟨g, lhs⟩
    rw [Matrix.inv_mul_of_invertible] at part
    have part2 :_:= congrArg (fun x ↦ x * (Matrix.transpose g)⁻¹) part
    simp at part2
    symm
    rw [Matrix.transpose_nonsing_inv]
    exact part2
  · simp
    exact a_tr.right

instance SO3_action_on_MAT : MulAction SO3 R3_raw where
  smul g v  := (Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℝ) v)
  one_smul v := Matrix.one_mulVec v
  mul_smul x y v := (
    Matrix.mulVec_mulVec v (x : Matrix (Fin 3) (Fin 3) ℝ) (y : Matrix (Fin 3) (Fin 3) ℝ)).symm

instance SO3_action_on_R3 : MulAction SO3 R3 := inferInstance

lemma SO3_smul_def (g : SO3) (v : R3) :
  g • v = to_R3 (Matrix.mulVec (g : MAT) v.ofLp) := rfl

noncomputable def normed : R3 → R3 := fun x ↦ (1 / ‖x‖) • x
lemma normed_in_S2:v ≠ 0 → normed v ∈ S2 := by
  intro nonz
  simp [normed, S2]
  rw [norm_smul]
  simp
  have _ :Invertible ‖v‖ := by
    apply invertibleOfNonzero
    exact mt norm_eq_zero.mp nonz
  apply inv_mul_cancel_of_invertible

-- Some Lemmas about modular arithmetic.

lemma ml {i j : ℕ} {m n : Fin (i * j)} : m ≠ n → m.divNat ≠ n.divNat ∨
  (m.divNat = n.divNat ∧ m.modNat ≠ n.modNat) := by

  contrapose!
  intro lhs
  let eqdiv := lhs.left
  let eqmod := lhs.right eqdiv
  have eq: (m.divNat, m.modNat) = (n.divNat, n.modNat) := by
    apply Prod.ext
    · exact eqdiv
    · exact eqmod

  have resm : _ := finProdFinEquiv.right_inv m
  have resn : _ := finProdFinEquiv.right_inv n
  calc m
  _ = finProdFinEquiv.toFun (finProdFinEquiv.invFun m) := by rw [resm]
  _ = finProdFinEquiv.toFun ((m.divNat, m.modNat)) := by simp
  _ = finProdFinEquiv.toFun ((n.divNat, n.modNat)) := by rw [eq]
  _ = finProdFinEquiv.toFun (finProdFinEquiv.invFun n) := by simp
  _ = n := by rw [resn]


lemma ml2 {i j : ℕ} {m n : Fin (i * j)} : m ≠ n → m.modNat ≠ n.modNat ∨
  (m.modNat = n.modNat ∧ m.divNat ≠ n.divNat) := by
  intro mneqn
  have res :_ := ml mneqn
  tauto
end TilleyBT

-- Adapted from BanachTarski/SatoUtils.lean.
namespace TilleyBT
/-- A bunch of definitions and lemmas used in defining the Sato subgroup. -/

abbrev ZMAT:= Matrix (Fin 3) (Fin 3) ℤ
abbrev Z3_raw := (Fin 3) → ℤ

def to_MAT (A : ZMAT) : MAT :=
  A.map (Int.castRingHom ℝ)

lemma to_MAT_inj : Function.Injective (to_MAT) := by
  exact Matrix.map_injective (RingHom.injective_int (Int.castRingHom ℝ))

lemma to_MAT_transp : to_MAT (Matrix.transpose A) = Matrix.transpose (to_MAT A) := by
  simp only [to_MAT]
  simp [Matrix.transpose_map]

lemma to_MAT_mul : to_MAT (A * B) = (to_MAT A) * (to_MAT B):= by
  simp only [to_MAT]
  rw [Matrix.map_mul]

lemma to_MAT_prod (L : List ZMAT) : to_MAT (L.prod) = (List.map to_MAT L).prod := by
  induction L with
  | nil => simp; simp [to_MAT]
  | cons x xs ih => rw [List.prod_cons]; simp [to_MAT_mul]; apply congrArg; exact ih


lemma to_MAT_pow : to_MAT (A^N) = (to_MAT A)^N := by
  let L := List.map (fun _  ↦ A) (List.range N)
  let ML := List.map to_MAT L
  calc to_MAT (A^N)
  _ = to_MAT (A^(L.length)) := by simp [L]
  _ = to_MAT L.prod := by
    rw [←List.prod_eq_pow_card]
    intro x xinL
    simp [L] at xinL
    exact xinL.right
  _ = ML.prod := by exact to_MAT_prod L
  _ = (to_MAT A) ^ ML.length := by
    rw [List.prod_eq_pow_card]
    intro x xinML
    simp [ML] at xinML
    simp [L] at xinML
    exact (xinML.right).symm
  _ = (to_MAT A) ^ N := by
    simp [ML]
    apply congrArg
    simp [L]


def mod7_Z (v : Z3_raw) : Z3_raw :=
![((v 0) % 7 : ℤ),
  ((v 1) % 7 : ℤ),
  ((v 2) % 7 : ℤ)]

lemma mod7_Z_additive (v u : Z3_raw) : mod7_Z (v + u) = mod7_Z (mod7_Z v + mod7_Z u) := by
  simp [mod7_Z]

lemma mod7_Z_idempotent (v : Z3_raw) : mod7_Z (mod7_Z (v)) = mod7_Z v := by
  simp [mod7_Z]


lemma mod_lemma_Z (A : ZMAT) (v : Z3_raw) :
  mod7_Z (Matrix.mulVec A (mod7_Z v)) = mod7_Z (Matrix.mulVec A v) := by
  have rrr : ∃(a1 a2 a3: ℤ), v = (mod7_Z v) + ((7:ℤ) • (![a1, a2, a3]:Z3_raw)) := by
    use ((v 0) - ((mod7_Z v) 0)) / 7
    use ((v 1) - ((mod7_Z v) 1)) / 7
    use ((v 2) - ((mod7_Z v) 2)) / 7
    ext i
    fin_cases i
    <;> simp
    <;> rw [Int.mul_ediv_cancel']
    <;> simp [mod7_Z]
    <;> exact Int.dvd_self_sub_emod

  obtain ⟨w1, w2, w3, prr⟩ := rrr
  nth_rewrite 2 [prr]
  simp only [Matrix.mulVec_add]
  rw [mod7_Z_additive]
  have zz: mod7_Z (Matrix.mulVec A ((7:ℤ) • (![↑w1, ↑w2, ↑w3]: Z3_raw))) = 0 := by
    rw [Matrix.mulVec_smul]
    simp [mod7_Z]
  rw [zz]
  simp
  rw [mod7_Z_idempotent]


lemma drop_eq_last {α} : ∀(M : Nat), ∀(L : List α), ∀{X : α},
  -- TODO: change this to a list induction, not induction on M
    (L.length = M + 1) ∧
    (L.getLast? = some X) ->
    L.drop M = [X] := by

  rintro M
  induction M with
  | zero =>
    · rintro L X ⟨hlen, hlast⟩

      have : ∃ Linit, L = Linit ++ [X] := by
        simpa [List.getLast?_eq_some_iff] using hlast

      obtain ⟨Linit, pLinit⟩ :=this

      simp
      rw [pLinit]
      simp

      have sublen : Linit.length = 0 := by
        have lem: L.length = Linit.length + 1 := by rw [pLinit]; exact List.length_append
        rw [hlen] at lem
        linarith [lem]

      exact List.length_eq_zero_iff.mp sublen
  | succ M pM =>
    -- now compute drop on an append

    · rintro L X ⟨hlen, hlast⟩

      have head_tail: ∃ head: α, ∃ tail : List α,  L= head::tail := by
        exact List.exists_cons_of_length_eq_add_one hlen
      let ⟨head, tail, pht ⟩ := head_tail
      rw [pht]
      rw [List.drop_succ_cons]
      have inter:_:= calc (M + 1 + 1)
        _ = L.length := hlen.symm
        _ = (head::tail).length := by rw [pht]
        _ = tail.length + 1 := List.length_cons


      have len_lem: tail.length = M + 1 := by linarith [inter]

      have last_lem: tail.getLast? = some X := by
        rw [pht] at hlast
        rw [List.getLast?_cons] at hlast
        have netail: ¬  (tail = [] ):= by
          by_contra empt
          have is_zero: tail.length = 0 := by
            apply List.isEmpty_iff_length_eq_zero.mp
            simp [empt]
          rw [is_zero] at len_lem
          linarith

        simp at hlast
        have not_none:_ := mt List.getLast?_eq_none_iff.mp netail

        have r0:_ := Option.getD_eq_iff.mp hlast
        rcases r0 with l | r
        · exact l
        · absurd not_none r.left
          trivial


      have res:_ := pM tail ⟨len_lem, last_lem⟩
      exact res


lemma diagonal_const_comm (d : ℝ) (k : ℕ) (M : MAT) :
(Matrix.diagonal (fun _ ↦ d))^k * M = M * (Matrix.diagonal (fun _ ↦ d))^k := by
  have flem : (fun _:Fin 3 ↦ d)^k = (fun _:Fin 3 ↦ d^k) := by
    ext x
    simp

  calc (Matrix.diagonal (fun _ ↦ d))^k * M
  _ = (Matrix.diagonal ((fun _ ↦ d)^k)) * M := by rw [Matrix.diagonal_pow (fun _:(Fin 3) ↦ d) k]
  _ = (Matrix.diagonal (fun _ ↦ d^k)) * M := by rw [flem]
  _ = (Matrix.diagonal ((fun _ ↦ d^k * (1:ℝ)))) * M := by simp
  _ = (Matrix.diagonal (d^k • (fun _ ↦ (1:ℝ)))) * M := by rfl
  _ = (d^k • (1:MAT)) • M := by rw [Matrix.diagonal_smul]; simp
  _ = d^k • M * 1 := by simp
  _ = d^k • (M * 1) := by simp
  _ = M * ((d^k) • 1) := by rw [←Matrix.mul_smul]
  _ = M * ((d^k) • Matrix.diagonal (fun _ ↦ (1:ℝ))) := by simp
  _ = M * (Matrix.diagonal (d^k • fun _ ↦ (1:ℝ))) := by rw [←Matrix.diagonal_smul]
  _ = M * (Matrix.diagonal (fun _ ↦ d^k * (1:ℝ))) := by rfl
  _ = M * (Matrix.diagonal (fun _ ↦ d^k)) := by simp
  _ = M * (Matrix.diagonal ((fun _ ↦ d)^k)) := by rw [←flem]
  _ = M * (Matrix.diagonal (fun _ ↦ d))^k := by
    rw [←Matrix.diagonal_pow (fun _:(Fin 3) ↦ d) k]


-- TODO: this should be a List induction on mats.  Get rid of the N param.
lemma zip_lemma : ∀ N : ℕ, ∀ mats : List MAT, ∀ d : ℝ ,
    (mats.length = N) → (Matrix.diagonal (fun _ ↦ d)^N * mats.prod =
    (List.map (fun M ↦ (Matrix.diagonal (fun _ ↦ d))* M) mats).prod) := by
    intro N
    induction N with
    | zero =>
      · intro mats d lhs
        simp
        have empty :_:= List.length_eq_zero_iff.mp lhs
        simp [empty]
    | succ N ih =>
      · intro mats d lhs

        have hprop : ∃H : MAT, ∃T : List MAT, mats = H::T := by
          exact List.exists_cons_of_length_eq_add_one lhs
        obtain ⟨H, T, pH⟩ := hprop
        have Tlen0: mats.length = T.length + 1 := by
          rw [pH]
          simp


        set D:= (Matrix.diagonal (fun x: Fin 3 ↦ d)) with Ddef
        set dmap := fun M:MAT ↦ D * M
        have res: _:= calc (Matrix.diagonal fun x ↦ d) ^ (N + 1) * mats.prod
          _ = D^(N+1) * mats.prod := by rw [←Ddef]
          _ = (D^N * D) * mats.prod := by rw [pow_add]; simp
          _ = (D * D^N) * mats.prod := by rw [diagonal_const_comm d N D]
          _ = (D * D^N) * (H::T).prod := by rw [pH]
          _ = (D * D^N) * (H * T.prod) := by exact List.prod_cons
          _ = ((D * D^N) * H) * T.prod := by rw [←mul_assoc]
          _ = (D * (D^N * H)) * T.prod := by rw [mul_assoc D]
          _ = (D * (H * D^N)) * T.prod := by rw [diagonal_const_comm d N H]
          _ = ((D * H) * D^N) * T.prod := by rw [←mul_assoc]
          _ = (D * H) * (D^N * T.prod) := by rw [mul_assoc]
          _ = (D * H) * (List.map dmap T).prod := by rw [ih]; linarith [Tlen0]
          _ = (dmap H) * (List.map dmap T).prod := by simp [dmap]
          _ = ((dmap H)::(List.map dmap T)).prod := by rw [←List.prod_cons]
          _ = (List.map dmap (H::T)).prod :=  by rw [List.map_cons]
          _ = (List.map dmap mats).prod :=  by simp [pH]

        simp [D]
        exact res

def sev_mat_Z := Matrix.diagonal (fun _ : Fin 3 ↦ (7:ℤ))
def sev_mat := to_MAT (sev_mat_Z)
noncomputable def seventh_mat := Matrix.diagonal (fun _ : Fin 3 ↦ (7⁻¹:ℝ))

lemma sev_mat_Z_mod_is_zero_lemma (N : ℕ) : N ≠ 0 →
mod7_Z (Matrix.col (sev_mat_Z ^ N) 0) = 0 := by
  intro Nnz
  simp [sev_mat_Z]
  rw [Matrix.diagonal_pow]
  have l: (fun (x:Fin 3) ↦ (7:ℤ)) ^ N = fun (x:Fin 3) ↦ (7:ℤ)^N := by
    ext x
    simp
  rw [l]
  simp
  simp [Pi.single]
  simp [mod7_Z]
  left
  exact Nnz

lemma inv7lemma : (sev_mat^N) * (seventh_mat^N) = 1 := by
  simp [sev_mat, seventh_mat]
  rw [Matrix.diagonal_pow]
  simp [sev_mat_Z]
  simp [to_MAT]
  rw [Matrix.diagonal_pow]
  rw [Matrix.diagonal_mul_diagonal]
  simp

lemma sevsevlem : (7:ℝ)⁻¹ • (7:ℝ)⁻¹  • (fun (_: Fin 3) ↦ (49:ℝ)) =
  fun (_:Fin 3) ↦ (1:ℝ) := by
  ext x
  simp
  norm_num

---------
/-- The entire remainder of the module is devoted to the proof of a
-- fact used in the definition of the Sato subgroup:
-- That wiithout loss of generality we can assume a member of the
-- kernel ends in σ
lemma wolog_zero {G : Type} [Group G] (h : FG2 →* G) (a : FG2) :
  (a ≠ 1) ∧ (h a = 1) → ∃a2 : FG2, (a2 ≠ 1) ∧ (h a2 = 1) ∧
  (FreeGroup.toWord a2).getLast? = some (0, true) -/

-- First some general lemmas about reducibility
lemma isreduced_of_take_of_reduced {α : Type u} (L : List (α × Bool)) (n : ℕ) :
  FreeGroup.IsReduced L → FreeGroup.IsReduced (L.take n):= by
    intro Lisreduced
    apply FreeGroup.isReduced_iff_not_step.mpr
    intro L2
    set T:= List.take n L with defT
    set D:= List.drop n L with defD
    by_contra is_step
    let L3 := L2 ++ D
    have biggerstep: FreeGroup.Red.Step L L3 := by
      rw [←List.take_append_drop n L]
      simp only [L3]
      rw [←defT]
      rw [←defD]
      apply FreeGroup.Red.Step.append_right
      exact is_step
    exact (FreeGroup.isReduced_iff_not_step.mp Lisreduced L3) biggerstep

lemma isreduced_of_drop_of_reduced {α : Type u} (L : List (α × Bool)) (n : ℕ) :
  FreeGroup.IsReduced L → FreeGroup.IsReduced (L.drop n):= by
    intro Lisreduced
    apply FreeGroup.isReduced_iff_not_step.mpr
    intro L2
    set T:= List.take n L with defT
    set D:= List.drop n L with defD
    by_contra is_step
    let L3 := T ++ L2
    have biggerstep: FreeGroup.Red.Step L L3 := by
      rw [←List.take_append_drop n L]
      simp only [L3]
      rw [←defT]
      rw [←defD]
      apply FreeGroup.Red.Step.append_left
      exact is_step
    exact (FreeGroup.isReduced_iff_not_step.mp Lisreduced L3) biggerstep


lemma isreduced_of_append_of_reduced_mismatching_boundary {α : Type u}
  {L M : List (α × Bool)} (p1 p2 : (α × Bool)) (pl : L.getLast? = some p1)
  (ph : M.head? = some p2) :
    (FreeGroup.IsReduced L) ∧ (FreeGroup.IsReduced M) ∧
    (p1.1 = p2.1 →  p1.2 = p2.2) → (FreeGroup.IsReduced (L ++ M)) := by
  rintro ⟨lisred, misred, arediff⟩
  simp [FreeGroup.IsReduced]
  apply List.isChain_append.mpr
  constructor
  · exact lisred
  constructor
  · exact misred
  intro x xlast
  simp at xlast
  intro y yfirst
  simp at yfirst
  rw [pl] at xlast
  rw [ph] at yfirst
  have p1isx:_:= Option.some_inj.mp xlast
  have p2isy:_:= Option.some_inj.mp yfirst
  rw [←p1isx, ←p2isy]
  exact arediff

lemma isReduced_of_replicate {a : chartype} :
  ∀{k : ℕ}, FreeGroup.IsReduced (List.replicate k a) := by
  simp [FreeGroup.IsReduced]
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      apply List.IsChain.cons_cons
      · simp
      exact ih

lemma isReduced_of_invRev_of_isReduced {w : List chartype} :
(FreeGroup.IsReduced w) → (FreeGroup.IsReduced (FreeGroup.invRev w)) := by
  intro w_isred
  have :_:= FreeGroup.isReduced_iff_not_step.mp w_isred
  apply FreeGroup.isReduced_iff_not_step.mpr
  intro L2
  have ininl2: L2 = FreeGroup.invRev (FreeGroup.invRev L2) := by rw [FreeGroup.invRev_invRev]
  rw [ininl2]
  by_contra is_step
  have res :_:= FreeGroup.Red.step_invRev_iff.mp is_step
  exact this (FreeGroup.invRev L2) res


lemma reduce_invRev_right_cancel {L : List chartype} :
FreeGroup.reduce ( L ++ FreeGroup.invRev L) = [] := by
   have ininlem: ( L ++ FreeGroup.invRev L) =
   ( FreeGroup.invRev (FreeGroup.invRev (L ++ FreeGroup.invRev L))) := by
     exact FreeGroup.invRev_invRev.symm
   rw [ininlem]
   rw [FreeGroup.reduce_invRev]
   rw [FreeGroup.invRev_append]
   rw [FreeGroup.reduce_invRev_left_cancel]
   simp

-- Next we define the number of trailing σ⁻¹ in a word.
def TailPred_f (w : List chartype) (n : ℕ) : Bool :=
  n ≤ w.length && w.drop (w.length - n) = List.replicate n ((0 : Fin 2), false)

abbrev lSet_type_f (w : List chartype) : Type := Fin (w.length + 1)

def S_f (w : List chartype) : Finset (lSet_type_f w) :=
  Finset.filter (fun n => TailPred_f w (n.val : ℕ)) Finset.univ

lemma TP_holds_of_zero_f (w : List chartype) : TailPred_f w 0 := by
  simp [TailPred_f]

lemma ne_S_f (w : List chartype) : (S_f w).Nonempty := by
  have mm: (Fin.ofNat (w.length + 1) 0) ∈ S_f w := by
    simp [S_f]
    exact TP_holds_of_zero_f w
  exact Set.nonempty_of_mem mm

def max_fin_f (w : List chartype) : lSet_type_f w :=
  Finset.max' (S_f w) (ne_S_f w)

def n_trail_sinv_f (w : List chartype) : ℤ := ((max_fin_f w) : ℤ)

def trailing_as_nat_f (w : List chartype) : ℕ := Int.toNat (n_trail_sinv_f w)

def leading_s_as_nat_f (w : List chartype) : ℕ := trailing_as_nat_f (FreeGroup.invRev w)

def leading_others_as_nat_f (w : List chartype) : ℕ :=
  Int.toNat (w.length - (n_trail_sinv_f w))

--

def all_sinv_f (w : List chartype) : Prop :=  n_trail_sinv_f w = w.length
def last_is_sigma_f (w : List chartype) : Prop := w.getLast? = some (0, true)

--
def all_s_f (w : List chartype) : Prop := w = List.replicate w.length (0, true)
def first_is_sinv_f (w : List chartype) : Prop := w.head? = some (0, false)

lemma if_not_all_sinv_w (w : List chartype) : (w ≠ []) ∧ (FreeGroup.IsReduced w) ∧
¬(all_sinv_f w) ∧ ¬(last_is_sigma_f w) →
∃ wc : List chartype,
  w = (wc ++ List.replicate (trailing_as_nat_f w) (0, false))  ∧
  (FreeGroup.IsReduced wc) ∧
  ∃b: Bool, (wc.getLast?) = some (1, b)  := by

  intro ⟨notone, is_reduced, notall, last_not_sigma⟩

  --

  set max_fin := max_fin_f w with mfdef
  set n_trail_sinvs := n_trail_sinv_f w with nts_def
  set trailing_as_nat : ℕ := trailing_as_nat_f w with trailing_def
  set leading_others_as_nat : ℕ := leading_others_as_nat_f w with leading_def

  have nts_pos : n_trail_sinvs ≥ 0 := by
    simp [n_trail_sinvs, n_trail_sinv_f]


  set all_sinv := all_sinv_f w with asdef
  set some_trailing_sinv := n_trail_sinvs > 0 with sts_def
  set  last_is_sigma := w.getLast? = some (0, true) with lis_def


  set S := S_f w with Sdef
  set ne_S := ne_S_f w with ne_S_def
  set TailPred := TailPred_f w with TPdef


  rcases (em some_trailing_sinv) with some_trail_sinv | no_trail_sinv

  · use w.take leading_others_as_nat
    have lannz: ¬ (leading_others_as_nat = 0) := by
      simp [all_sinv] at notall
      simp [leading_others_as_nat, leading_others_as_nat_f]
      simp [n_trail_sinv_f]
      simp [all_sinv_f] at notall
      simp [n_trail_sinv_f] at notall
      apply Fin.lt_last_iff_ne_last.mpr
      by_contra badeq
      rw [badeq] at notall
      simp at notall

    have first_part: w = (w.take leading_others_as_nat ++
      List.replicate trailing_as_nat (0, false))  := by

      simp [leading_others_as_nat, leading_others_as_nat_f]
      simp [n_trail_sinv_f]

      have ss: max_fin = S.max' ne_S := rfl
      have cond:_ := (Finset.max'_eq_iff S ne_S max_fin).mp ss
      simp [S, S_f] at cond
      simp [TailPred_f] at cond
      let cond1 := cond.left.right
      nth_rewrite 1 [←List.take_append_drop (w.length - max_fin) w]
      apply congrArg
      rw [cond1]
      rfl

    constructor
    · exact first_part
  --

    set case := (List.take leading_others_as_nat w).getLast? with cset
    rcases (em case.isNone) with case_is_none | case_is_some
    · exfalso
      simp [case] at case_is_none
      simp [lannz] at case_is_none
      exact notone case_is_none

    constructor
    · exact isreduced_of_take_of_reduced w leading_others_as_nat is_reduced

  --
    simp at case_is_some
    have issome:_:= Option.isSome_iff_ne_none.mpr case_is_some
    have existssome :_:= Option.isSome_iff_exists.mp issome
    obtain ⟨r, pr⟩ := existssome

    have opts :_:= wopts r

    rcases opts with st | sf | tt | tf

    · exfalso
      rw [st] at pr
      rw [pr] at cset
      have bad: w = (List.take (leading_others_as_nat-1) w) ++ [(0, true)] ++
        List.replicate trailing_as_nat (0, false) := by
        nth_rewrite 1 [first_part]
        apply congrArg (fun L ↦ L ++ List.replicate trailing_as_nat (0, false))
        have swt: leading_others_as_nat = leading_others_as_nat.pred + 1 := by
          rcases (Nat.eq_zero_or_eq_succ_pred leading_others_as_nat) with z | nz
          · exfalso; exact lannz z
          exact nz

        nth_rewrite 1 [swt]
        rw [List.take_succ]
        simp
        rw [cset]
        rw [List.getLast?_take]
        simp [lannz]
        rw [Option.or_of_isSome]
        simp
        simp [leading_others_as_nat, leading_others_as_nat_f]
        simp [n_trail_sinv_f]
        change w.length - (↑(max_fin_f w) + 1) < w.length
        have gtl : 0 < (↑(max_fin_f w)) + (1:ℕ) := by
          exact Nat.succ_pos ↑(max_fin_f w)
        apply Nat.sub_lt_self gtl
        simp [all_sinv, all_sinv_f, n_trail_sinv_f] at notall
        omega

      have swll: trailing_as_nat = trailing_as_nat.pred + 1 := by
        rcases (Nat.eq_zero_or_eq_succ_pred trailing_as_nat) with z | nz
        · simp [some_trailing_sinv] at some_trail_sinv
          simp [trailing_as_nat, trailing_as_nat_f]
          omega
        --
        rw [nz]
        simp

      have badbad: ¬ (FreeGroup.IsReduced w) := by

        by_contra isred
        have :_:= FreeGroup.isReduced_iff_not_step.mp isred

        rw [swll] at bad
        rw [List.replicate_succ] at bad
        let L2 := ((List.take (leading_others_as_nat - 1) w) ++
          (List.replicate trailing_as_nat.pred (0, false)))
        have somestep: FreeGroup.Red.Step w L2 := by
          rw [bad]
          simp [L2]
          apply (FreeGroup.Red.Step.append_left_iff (List.take (leading_others_as_nat - 1) w) ).mpr
          apply FreeGroup.Red.Step.cons_not

        exact (this L2) somestep

      exact badbad is_reduced

  --
    · exfalso
      rw [sf] at pr
      rw [pr] at cset


      have wrong_bound: (n_trail_sinvs + 1) ≤ w.length ∧
        w.drop (w.length - (max_fin + 1)) = List.replicate (max_fin + 1) (0, false) := by

        constructor
        · simp [all_sinv, all_sinv_f, n_trail_sinv_f] at notall
          simp [n_trail_sinvs, n_trail_sinv_f]
          omega
        --
        have triv0: w.length - (max_fin + 1) = (w.length - max_fin) - 1 := by omega

        rw [triv0]

        have ltlem: max_fin < w.length := by
          simp [all_sinv] at notall
          simp [all_sinv_f, n_trail_sinv_f] at notall
          omega

        have ss: max_fin = S.max' ne_S := rfl
        have cond:_ := (Finset.max'_eq_iff S ne_S max_fin).mp ss
        simp [S, S_f] at cond
        simp [TailPred_f] at cond
        let cond1 := cond.left.right
        rw [List.replicate_succ]
        rw [←cond1]
        rw [List.drop_sub_one]
        · have yyy:  ((0, false) :: List.drop (w.length - ↑max_fin) w)  =
            ([(0, false)] ++ List.drop (w.length - ↑max_fin) w):= rfl
          rw [yyy]
          apply congrArg (fun L ↦ L ++ List.drop (w.length - ↑max_fin) w)
          simp
          rw [cset]
          simp [leading_others_as_nat]
          rw [List.getLast?_take]
          simp [all_sinv, all_sinv_f, n_trail_sinv_f] at notall
          simp [leading_others_as_nat_f]
          simp [n_trail_sinv_f]
          simp [max_fin]
          have bndlem: ¬(w.length ≤ ↑(max_fin_f w) ) := by omega
          simp [bndlem]
          rw [Option.or_of_isSome]
          simp
          omega
        have bblem: ↑max_fin < w.length := by
          exact ltlem
        omega

      have ss: max_fin = S.max' ne_S := rfl
      have cond:_ := (Finset.max'_eq_iff S ne_S max_fin).mp ss
      simp [S, S_f] at cond
      simp [TailPred_f] at cond
      let cond2 := cond.right
      have badbad :_ := cond2 (max_fin + 1)
      have first_pred: ↑(max_fin + 1) ≤ w.length := by exact Fin.is_le (max_fin + 1)
      have worse :_:= badbad first_pred
      have second_pred: List.drop (w.length - ↑(max_fin + 1)) w =
        List.replicate ↑(max_fin + 1) (0, false)  := by
        have intm: _:= cond.left.right
        have triv2: ↑(max_fin + 1) = (↑max_fin) + (1:ℕ) := by
          simp [all_sinv] at notall
          simp [all_sinv_f, n_trail_sinv_f] at notall
          have uu: max_fin.val < w.length := by
            apply Fin.val_lt_last
            by_contra iop
            simp [max_fin] at iop
            rw [iop] at notall
            simp at notall
          exact Fin.val_add_one_of_lt uu

        have triv1: w.length - ↑(max_fin + 1) = (w.length - ↑max_fin) - 1 := by omega
        rw [triv1]
        rw [triv2]

        rw [List.replicate_succ]
        rw [←intm]

        rw [List.drop_sub_one]
        · have yyy:  ((0, false) :: List.drop (w.length - ↑max_fin) w)  =
            ([(0, false)] ++ List.drop (w.length - ↑max_fin) w):= rfl
          rw [yyy]
          apply congrArg (fun L ↦ L ++ List.drop (w.length - ↑max_fin) w)
          simp
          rw [cset]
          simp [leading_others_as_nat, leading_others_as_nat_f]
          simp [n_trail_sinv_f]
          rw [List.getLast?_take]
          have easy:  ¬(w.length - ↑max_fin = 0 ) := by
            by_contra badeq
            simp [all_sinv] at notall
            simp [all_sinv_f, n_trail_sinv_f] at notall
            omega

          simp [max_fin] at easy
          simp [easy]
          rw [Option.or_of_isSome]
          simp
          omega
        --
        omega

      have even_worse :_:= worse second_pred
      rw [Fin.add_one_le_iff] at even_worse
      simp [all_sinv] at notall
      simp [all_sinv_f, n_trail_sinv_f] at notall
      exact notall (congrArg (fun x ↦ x.val) even_worse)
      --

    · use true
      rwa [tt] at pr
    · use false
      rwa [tf] at pr


  ----
  -- else no_trailing_sinv
  simp [some_trailing_sinv] at no_trail_sinv
  use w
  constructor
  · simp [trailing_as_nat, trailing_as_nat_f]
    exact no_trail_sinv
  --
  constructor
  · exact is_reduced
  -- by cases -on getlast, using last_not_sigma and no_trail_sinv.
  rcases (em (w.getLast?.isNone))  with last_is_none | last_not_none
  · simp at last_is_none
    exfalso
    exact notone last_is_none
  --
  have enone:  w.getLast? ≠ none := by apply mt (Option.isNone_iff_eq_none.mpr) last_not_none
  have issome:_:= Option.isSome_iff_ne_none.mpr enone
  have existssome :_:= Option.isSome_iff_exists.mp issome
  obtain ⟨r, pr⟩ := existssome   --
  rcases (wopts r) with d1 | d2 | d3 | d4
  --
  · rw [d1] at pr
    simp [last_is_sigma_f] at last_not_sigma
    exfalso
    exact last_not_sigma pr
  --
  · exfalso
    rw [d2] at pr

    have badel: (1 ≤ w.length) ∧ (List.drop (w.length - 1) w = List.replicate 1 (0, false)) := by
      constructor
      · by_contra notgt1
        simp at notgt1
        exact notone notgt1
      --
      simp [List.replicate_one]
      rw [List.drop_length_sub_one]
      · simp
        rw [List.getLast?_eq_getLast] at pr
        · exact Option.some.inj pr
      --
        exact notone
      --
      exact notone

    have tsts:  S.max' ne_S= max_fin := rfl
    have cond:_ := (Finset.max'_eq_iff S ne_S  max_fin).mp tsts
    simp [S, S_f, TailPred_f] at cond
    have bnd :_:= cond.right 1

    simp [lSet_type_f] at bnd
    have melem :1 % (w.length + 1) = 1 := by
      have wnz: (w.length + 1) ≠ 0 := by
        exact Ne.symm (Nat.zero_ne_add_one w.length )
      apply (Nat.mod_eq_iff_lt wnz).mpr
      linarith

    rw [melem] at bnd

    have bad: 1 ≤ max_fin := bnd badel.left badel.right

    simp [n_trail_sinvs] at no_trail_sinv
    simp [n_trail_sinv_f] at no_trail_sinv
    simp [max_fin] at bad
    rw [no_trail_sinv] at bad
    have :_:= Fin.le_iff_val_le_val.mp bad
    simp at this
    exact notone this

  --
  · use true
    rw [d3] at pr
    exact pr

  ---
  use false
  rw [d4] at pr
  exact pr

   --

lemma all_sinv_equiv (w : List chartype) : all_sinv_f w →
  w = List.replicate (w.length) (0, false) := by
  simp [all_sinv_f, n_trail_sinv_f]
  intro predi
  have tsts:  ((S_f w).max') (ne_S_f w)= (max_fin_f w ):= rfl
  have cond:_ := (Finset.max'_eq_iff (S_f w) (ne_S_f w)  (max_fin_f w)).mp tsts
  simp [S_f, TailPred_f] at cond
  rw [predi] at cond
  have res:_:= cond.left.right
  simp at res
  exact res

lemma leading_trailing : trailing_as_nat_f (FreeGroup.invRev w) = leading_s_as_nat_f w := by
  simp [leading_s_as_nat_f]


lemma collapse_replics_1 (nf nt : ℕ) :  FreeGroup.reduce (
    List.replicate (nf) (σchar, false) ++
    List.replicate (nt) (σchar, true)
  ) = if nf = nt
  then [] else
  if (nf > nt) then List.replicate (nf - nt) (σchar, false)
  else List.replicate (nt - nf) (σchar, true)
  := by
    set A := List.replicate nf (σchar, false) with Adef
    set B := List.replicate nt (σchar, true) with Bdef
    rcases (em (nf=nt)) with eq | neq
    · simp [eq]
      have invlem: A = FreeGroup.invRev B := by
        simp [A, B]
        simp [FreeGroup.invRev]
        exact eq

      rw [invlem]
      exact FreeGroup.reduce_invRev_left_cancel
    · simp [neq]
      rcases (em (nt < nf )) with tlf | flt
      · simp [tlf]
        have xyz1:  A = List.replicate (nf - nt) (σchar, false) ++ (FreeGroup.invRev B) := by
          simp [A, B]
          simp [FreeGroup.invRev]
          omega
        rw [xyz1]
        rw [List.append_assoc]
        rw [←FreeGroup.reduce_append_reduce_reduce]
        rw [FreeGroup.reduce_invRev_left_cancel]
        simp
      · simp [flt]
        have xyz2:  B = (FreeGroup.invRev A) ++ List.replicate (nt - nf) (σchar, true) := by
          simp [A, B]
          simp [FreeGroup.invRev]
          omega

        rw [xyz2]
        rw [←List.append_assoc]
        rw [←FreeGroup.reduce_append_reduce_reduce]
        have trt: FreeGroup.reduce (A ++ FreeGroup.invRev A) = [] := by
          exact reduce_invRev_right_cancel
        rw [trt]
        simp

lemma collapse_replics_2 (n : ℕ) : FreeGroup.reduce (
  (List.replicate n (σchar, false)) ++
  (List.replicate (n + 1) (σchar, true))
  ) = [(σchar, true)] := by
    rw [(collapse_replics_1 n (n+1))]
    simp


lemma if_not_all_init_s_w (w : List chartype) : (w ≠ []) ∧ (FreeGroup.IsReduced w) ∧
¬(all_s_f w) ∧ ¬(first_is_sinv_f w) →
∃ wc : List chartype,
  w = (List.replicate (leading_s_as_nat_f w) (0, true) ++ wc)  ∧
  (FreeGroup.IsReduced wc) ∧
  ∃b: Bool, (wc.head?) = some (1, b)  := by
  intro ⟨notone, is_reduced, notall, first_not_sinv⟩
  set w_inv := FreeGroup.invRev w with w_inv_def
  have cond1: w_inv ≠ []:= by
    simp [w_inv]
    by_contra isempt
    apply congrArg FreeGroup.invRev at isempt
    simp at isempt
    exact notone isempt

  have cond2: FreeGroup.IsReduced w_inv := by
    simp [w_inv]
    have redtwic: FreeGroup.reduce (FreeGroup.invRev w) = (FreeGroup.invRev w) := by
      calc FreeGroup.reduce (FreeGroup.invRev w)
      _ = FreeGroup.invRev (FreeGroup.reduce w) := FreeGroup.reduce_invRev
      _ = FreeGroup.invRev w := by rw [FreeGroup.isReduced_iff_reduce_eq.mp (is_reduced)]
    exact FreeGroup.isReduced_iff_reduce_eq.mpr redtwic

  have cond3: ¬ (all_sinv_f w_inv) := by
    by_contra all_sigs'
    simp [w_inv] at all_sigs'
    have all_sigs : _:= all_sinv_equiv (FreeGroup.invRev w) all_sigs'
    simp [all_s_f] at notall
    apply congrArg FreeGroup.invRev at all_sigs
    simp [FreeGroup.invRev_invRev] at all_sigs
    rw [all_sigs] at notall
    simp at notall
    simp [FreeGroup.invRev] at notall

  have cond4: ¬last_is_sigma_f w_inv := by
    by_contra last_is_s
    simp [last_is_sigma_f] at last_is_s
    simp [w_inv] at last_is_s
    simp [FreeGroup.invRev] at last_is_s
    simp [first_is_sinv_f] at first_not_sinv
    exact first_not_sinv last_is_s

  have :_:= if_not_all_sinv_w (w_inv) ⟨cond1, cond2, cond3, cond4⟩
  obtain ⟨wc_inv, p_wc_inv⟩ := this

  use FreeGroup.invRev wc_inv


  constructor
  · calc w
      _ = FreeGroup.invRev w_inv := by simp [w_inv]
      _ = FreeGroup.invRev (wc_inv ++ List.replicate (trailing_as_nat_f w_inv) (0, false)) := by
        nth_rewrite 1 [p_wc_inv.left]; rfl
      _ = FreeGroup.invRev (List.replicate (trailing_as_nat_f w_inv) (0, false)) ++
        FreeGroup.invRev (wc_inv) := FreeGroup.invRev_append
      _ = List.replicate (leading_s_as_nat_f w) (0, true) ++ FreeGroup.invRev wc_inv := by
        simp [FreeGroup.invRev]; exact leading_trailing

  constructor
  · exact isReduced_of_invRev_of_isReduced (p_wc_inv.right.left)

  obtain ⟨c, pc⟩ := p_wc_inv.right.right
  use ¬c
  simp
  simp [FreeGroup.invRev]
  exact pc

--- Without loss of generality we can assume a member of the kernel ends in σ
lemma wolog_zero {G : Type} [Group G] (h : FG2 →* G) (a : FG2) :
  (a ≠ 1) ∧ (h a = 1) → ∃a2 : FG2, (a2 ≠ 1) ∧ (h a2 = 1) ∧
  (FreeGroup.toWord a2).getLast? = some (0, true) := by

  rintro ⟨aneq1, image_is_one⟩

  set w: List chartype := FreeGroup.toWord a with w_same
  set max_fin := max_fin_f w with mfdef
  set n_trail_sinvs := n_trail_sinv_f w with nts_def
  set trailing_as_nat : ℕ := trailing_as_nat_f w with trailing_def

  have nts_pos : n_trail_sinvs ≥ 0 := by
    simp [n_trail_sinvs, n_trail_sinv_f]


  set all_sinv := all_sinv_f w with asdef
  set some_trailing_sinv := n_trail_sinvs > 0 with sts_def
  set  last_is_sigma := w.getLast? = some (0, true) with lis_def


  set S := S_f w with Sdef
  set ne_S := ne_S_f w with ne_S_def
  set TailPred := TailPred_f w with TPdef


  have w_isreduced: FreeGroup.IsReduced w := by
    have sim: FreeGroup.IsReduced (FreeGroup.toWord a) := FreeGroup.isReduced_toWord
    rwa [←w_same] at sim

  have notone :  w ≠ ([]: List chartype) := by
    intro cont
    simp [w] at cont
    exact aneq1 cont

  have wlen: w.length ≠ 0  := (mt List.length_eq_zero_iff.mp) notone


  have if_all_sinv: all_sinv → ((w.head?) = some (0, false)) := by
    intro is_all
    simp [all_sinv, all_sinv_f, n_trail_sinv_f] at is_all
    simp [max_fin_f] at is_all
    let typed_length := Fin.ofNat (w.length + 1) w.length
    have cond:_ := (Finset.max'_eq_iff S ne_S typed_length).mp
    have pred: S.max' ne_S = typed_length := by
      ext
      rw [is_all]
      simp [typed_length]

    have max_has_property:_ := (cond pred).left
    simp [S, S_f, TailPred_f] at max_has_property
    have drp : _ := max_has_property.right
    simp [typed_length] at drp
    rw [drp]
    rw [List.head?_replicate]
    simp [notone]


  -------------------------
  -- Our new kernel element
  -------------------------


  have dec_all_sinv : Decidable all_sinv := Classical.propDecidable all_sinv
  have dec_last_is_sigma : Decidable last_is_sigma := Classical.propDecidable last_is_sigma

  let a2: FG2 :=  dite last_is_sigma (fun _ => a) (fun _ =>
    dite all_sinv (fun _ => a⁻¹) (fun _ =>
      σ ^ (-n_trail_sinvs - 1) * a * σ ^ (n_trail_sinvs + 1)))

  have still_in_kernel: h a2 = 1 := by

    simp [a2]

    rcases (em last_is_sigma) with last_is_sig | last_not_sig
    · simp [last_is_sig]
      exact image_is_one
    --
    rcases (em all_sinv) with all | notall
    · simp [last_not_sig]
      simp [all]
      exact image_is_one
    --
    simp [notall]
    simp [last_not_sig]
    rw [image_is_one]
    simp
    rw [←zpow_add (h σ)]
    norm_num

  set w2 := FreeGroup.toWord a2 with w2_same

  have w2_isreduced: FreeGroup.IsReduced w2 := by
    have sim: FreeGroup.IsReduced (FreeGroup.toWord a2) := FreeGroup.isReduced_toWord
    rwa [←w2_same] at sim

  have check_same: a2 = FreeGroup.mk w2 := FreeGroup.mk_toWord.symm


  set N := w2.length with w2_len_lem


  have end_lemma: w2.getLast? =  some (0, true) := by

    simp [w2]
    simp [a2]
    rcases (em last_is_sigma) with last_is_sig | last_not_sig
    · simp [last_is_sig]
      simp [last_is_sigma] at last_is_sig
      simp [w] at last_is_sig
      exact last_is_sig


    rcases (em all_sinv) with all | notall

    · simp [all]
      simp [last_not_sig]

      change (FreeGroup.invRev w).getLast? = some (0, true)
      simp [FreeGroup.invRev]


      rw [if_all_sinv all]
    --
    simp [notall]
    simp [last_not_sig]

    have last_not_sigma: ¬last_is_sigma_f w := by
      simp [last_is_sigma_f]
      simpa [last_is_sigma] using last_not_sig


    have res:_:= if_not_all_sinv_w w ⟨notone, w_isreduced, notall, last_not_sigma⟩
    rw [←trailing_def] at res

    obtain ⟨wc, pwc⟩ := res
    rw [mul_assoc]
    simp [FreeGroup.toWord_mul]
    rw [←w_same]
    rw [pwc.left]
    rw [List.append_assoc wc]
    have eqpows: σ ^ (n_trail_sinvs + 1) = σ ^ (trailing_as_nat + 1) := by rfl
    rw [eqpows]
    simp
    simp [σchar]
    nth_rewrite 2 [←FreeGroup.reduce_append_reduce_reduce]

    have rrr: FreeGroup.reduce wc = wc := by
      apply FreeGroup.isReduced_iff_reduce_eq.mp
      exact pwc.right.left

    rw [rrr]


    have replemma2: FreeGroup.reduce ((List.replicate trailing_as_nat ((0 : Fin 2), false)) ++
      (List.replicate (trailing_as_nat + 1) ((0 : Fin 2), true))) = [((0 : Fin 2), true)] := by
      exact collapse_replics_2 trailing_as_nat
    rw [replemma2]


    have redlem2: FreeGroup.reduce (wc ++ [(0, true)]) = wc ++ [(0, true)] := by
      apply FreeGroup.isReduced_iff_reduce_eq.mp
      obtain ⟨b, pb⟩ := pwc.right.right
      apply isreduced_of_append_of_reduced_mismatching_boundary (1, b) (0, true)
      · exact pb
      --
      · simp
      --
      constructor
      · exact pwc.right.left
      constructor
      · simp
      simp


    simp [redlem2]


    have powlem: σ ^ (-n_trail_sinvs - 1) = σ⁻¹ ^ (trailing_as_nat + 1) := by
      change σ ^ (-n_trail_sinvs - 1) = σ⁻¹ ^ ((trailing_as_nat + 1): ℤ)
      rw [inv_zpow']
      simp [trailing_as_nat, trailing_as_nat_f]
      simp [n_trail_sinvs, n_trail_sinv_f]
      apply congrArg
      linarith


    rw [powlem]
    rw [FreeGroup.toWord_pow]
    simp
    simp [FreeGroup.invRev]
    simp [σchar]


    set wr := wc ++ [(0, true)] with wr_def
    have wr_is_reduced : FreeGroup.IsReduced wr := by
      simp [wr]
      apply FreeGroup.isReduced_iff_reduce_eq.mpr
      exact redlem2

    rcases (em (¬first_is_sinv_f wr)) with no_first_not_sinv | yes_first_is_sinv


    · have cond1 : wr ≠ [] := by simp [wr]
      have cond2 : FreeGroup.IsReduced wr := by exact wr_is_reduced

      have cond3 : ¬(all_s_f wr) := by
        by_contra act_all
        simp [wr] at act_all

        simp [all_s_f] at act_all
        rw [List.replicate_succ'] at act_all
        apply List.append_inj at act_all
        simp at act_all
        have pwc3: ∃ b, wc.getLast? = some (1, b) := pwc.right.right
        rw [act_all] at pwc3
        rw [List.getLast?_replicate] at pwc3
        simp at pwc3


      have cond4 : ¬(first_is_sinv_f wr) := by exact no_first_not_sinv


      have res2:_:= if_not_all_init_s_w wr ⟨cond1, cond2, cond3, cond4⟩
      obtain ⟨wd, wdp⟩ := res2


      rw [wdp.left]
      rw [←List.append_assoc]
      rw [←FreeGroup.reduce_append_reduce_reduce]

      have redlemagain: ∃k: ℕ, ∃b:Bool, FreeGroup.reduce
            (List.replicate (trailing_as_nat + 1) ((0:Fin 2), false) ++
            List.replicate (leading_s_as_nat_f wr) ((0: Fin 2), true)) =
            List.replicate k (0, b) := by
              let a:= trailing_as_nat + 1
              let b := leading_s_as_nat_f wr
              rw [←σ_def]
              rw [collapse_replics_1 a b]
              rcases (em (a = b)) with c1 | c2
              · simp [c1]
              --
              simp [c2]
              rcases (em (b < a)) with d1 | d2
              · simp [d1]
              simp [d2]

      obtain ⟨k, b, pkb⟩ := redlemagain
      rw [pkb]
      have isredalready: FreeGroup.reduce (List.replicate k (0, b) ++ FreeGroup.reduce wd) =
        List.replicate k (0, b) ++ FreeGroup.reduce wd := by
          rcases (em (k = 0)) with k_is_zero | k_nonzero
          · simp [k_is_zero]
          --
          apply FreeGroup.isReduced_iff_reduce_eq.mp
          obtain ⟨b', pb'⟩ := wdp.right.right
          apply isreduced_of_append_of_reduced_mismatching_boundary (0, b) (1, b')
          · simp [List.getLast?_replicate]
            exact k_nonzero
          · rw [FreeGroup.isReduced_iff_reduce_eq.mp wdp.right.left]
            exact pb'
          constructor
          · exact isReduced_of_replicate
          --
          constructor
          · apply FreeGroup.isReduced_iff_reduce_eq.mpr
            simp
          simp

      rw [isredalready]

      have wdredstep : FreeGroup.reduce (wd) = wd := by
        exact FreeGroup.isReduced_iff_reduce_eq.mp (wdp.right.left)

      rw [wdredstep]
      have wdne: wd ≠ [] := by
        by_contra bad
        rw [bad] at wdp
        simp at wdp

      rw [List.getLast?_append_of_ne_nil _ wdne]
      have samelast : wd.getLast? = wr.getLast? := by
        rw [wdp.left]
        symm
        apply List.getLast?_append_of_ne_nil
        exact wdne

      rw [samelast]

      simp [wr]

    ------
    --yes_first_is_sinv : ¬¬first_is_sinv_f wc
    have ared: FreeGroup.reduce (List.replicate (trailing_as_nat + 1) (0, false) ++ wr) =
    (List.replicate (trailing_as_nat + 1) (0, false) ++ wr) := by
      simp [first_is_sinv_f] at yes_first_is_sinv
      apply FreeGroup.isReduced_iff_reduce_eq.mp
      apply isreduced_of_append_of_reduced_mismatching_boundary (0, false) (0,false)
      · apply List.getLast?_replicate
      · exact yes_first_is_sinv
      constructor
      · exact isReduced_of_replicate
      constructor
      · exact wr_is_reduced
      simp

    rw [ared]

    have wrne: wr ≠ [] := by
      simp [wr]

    rw [List.getLast?_append_of_ne_nil _ wrne]
    simp [wr]

  have a2_ne_one : a2 ≠ 1 := by
    by_contra badeq
    apply congrArg FreeGroup.toWord at badeq
    rw [←w2_same] at badeq
    simp at badeq
    rw [badeq] at end_lemma
    simp at end_lemma

  exact ⟨a2, a2_ne_one, still_in_kernel, end_lemma⟩
end TilleyBT

-- Adapted from BanachTarski/Sato.lean.
namespace TilleyBT
/-- We define the Sato Subgroup of SO3
and show it is isomorphic to the free group on two generators. -/

-- It will be easier to work with some integer valued matrices (not in SO(3))
-- and occassionally reduce mod 7.

def M_s_Z : ZMAT := !![
  6, 2, 3;
  2, 3, -6;
  -3, 6, 2;
  ]

def M_t_Z : ZMAT := !![
  2, -6, 3;
  6, 3, 2;
  -3, 2, 6;
]

def M_s_Z_trans : ZMAT := !![
  6, 2, -3;
  2, 3, 6;
  3, -6, 2;
]

def M_t_Z_trans : ZMAT := !![
  2, 6, -3;
  -6, 3, 2;
  3, 2, 6;
]

lemma M_s_Z_transpose_def : Matrix.transpose M_s_Z = M_s_Z_trans := by
  simp [M_s_Z, M_s_Z_trans, Matrix.transpose]
  ext i j
  fin_cases i, j
  <;> simp


lemma M_t_Z_transpose_def : Matrix.transpose M_t_Z = M_t_Z_trans := by
  simp [M_t_Z, M_t_Z_trans, Matrix.transpose]
  ext i j
  fin_cases i, j
  <;> simp



lemma fnlem_s : M_s_Z * M_s_Z_trans = Matrix.diagonal 49 := by
  simp [M_s_Z, M_s_Z_trans, Matrix.diagonal]
  ext i j
  fin_cases i, j
  <;> simp



lemma fnlem_t : M_t_Z * M_t_Z_trans = Matrix.diagonal 49 := by
  simp [M_t_Z, M_t_Z_trans, Matrix.diagonal]
  ext i j
  fin_cases i, j
  <;> simp


def M_s : MAT := to_MAT M_s_Z
def M_t : MAT := to_MAT M_t_Z
lemma ms_def : M_s = to_MAT M_s_Z := rfl
lemma mt_def : M_t = to_MAT M_t_Z := rfl

-- Here are the actual generators of the subgroup
noncomputable def M_s_normed : MAT := ((1/7):ℝ) • M_s
noncomputable def M_t_normed : MAT := ((1/7):ℝ) • M_t

lemma M_s_normed_transpose_def : Matrix.transpose M_s_normed = ((1/7):ℝ) • to_MAT M_s_Z_trans := by
  simp only [M_s_normed]
  rw [Matrix.transpose_smul]
  apply congrArg (fun x => ((1/7):ℝ) • x)
  simp only [M_s]
  rw [←to_MAT_transp]
  apply congrArg to_MAT
  exact M_s_Z_transpose_def


lemma M_t_normed_transpose_def : Matrix.transpose M_t_normed = ((1/7):ℝ) • to_MAT M_t_Z_trans := by
  simp only [M_t_normed]
  rw [Matrix.transpose_smul]
  apply congrArg (fun x => ((1/7):ℝ) • x)
  simp only [M_t]
  rw [←to_MAT_transp]
  apply congrArg to_MAT
  exact M_t_Z_transpose_def


lemma M_s_normed_is_special : M_s_normed ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    rw [M_s_normed_transpose_def]
    simp [M_s_normed]
    simp [M_s]
    rw [←to_MAT_mul]
    rw [fnlem_s]
    norm_num
    simp [to_MAT]
    rw [←Matrix.diagonal_smul]
    rw [←Matrix.diagonal_smul]
    rw [sevsevlem]
    simp
  · rw [Matrix.det_fin_three]
    rw [M_s_normed, M_s, M_s_Z, to_MAT]
    norm_num
    simp
    norm_num


lemma M_t_normed_is_special : M_t_normed ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    rw [M_t_normed_transpose_def]
    simp [M_t_normed]
    simp [M_t]
    rw [←to_MAT_mul]
    rw [fnlem_t]
    norm_num
    simp [to_MAT]
    rw [←Matrix.diagonal_smul]
    rw [←Matrix.diagonal_smul]
    rw [sevsevlem]
    simp
  · rw [Matrix.det_fin_three]
    rw [M_t_normed, M_t, M_t_Z, to_MAT]
    norm_num
    simp
    norm_num

-- The generators as members of SO3
noncomputable def s_op_n : SO3 := ⟨M_s_normed, M_s_normed_is_special⟩
noncomputable def t_op_n : SO3 := ⟨M_t_normed, M_t_normed_is_special⟩

noncomputable def s_i_op_n : SO3 := s_op_n⁻¹
lemma s_i_op_n_def : s_i_op_n = s_op_n⁻¹ := rfl
noncomputable def t_i_op_n : SO3 := t_op_n⁻¹
lemma t_i_op_n_def : t_i_op_n = t_op_n⁻¹ := rfl

-- Here we define the "inverses" of the non-normalized and normalized matrices.
def M_s_i_Z : ZMAT := !![
  6, 2, -3;
  2, 3, 6;
  3, -6, 2;
  ]

def M_s_i : MAT := to_MAT M_s_i_Z

lemma msi_def : M_s_i = to_MAT M_s_i_Z := rfl

lemma msinv_lem : M_s_i * M_s = Matrix.diagonal (fun _ : (Fin 3) ↦ (49:ℝ)) := by

  simp [M_s_i, M_s, M_s_Z, M_s_i_Z, Matrix.diagonal]
  rw [←to_MAT_mul]
  ext i j
  fin_cases i, j
  <;> simp
  <;> simp [to_MAT]



lemma msinv_lem2 : M_s * M_s_i = Matrix.diagonal (fun _ : (Fin 3) ↦ (49:ℝ)) := by
  simp [M_s_i, M_s, M_s_Z, M_s_i_Z, Matrix.diagonal]
  rw [←to_MAT_mul]
  ext i j
  fin_cases i, j
  <;> simp
  <;> simp [to_MAT]


lemma s_i_op_n_equiv : s_i_op_n.val =  (7 :ℝ)⁻¹ • M_s_i := by
  simp [s_i_op_n]
  simp [Inv.inv]
  simp [star]
  simp [Matrix.transpose]
  simp [s_op_n]
  simp [M_s_normed]
  simp [M_s, M_s_i, M_s_Z, to_MAT, M_s_i_Z]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> rfl

lemma s_i_op_n_equiv_2 : (7:ℝ) • s_i_op_n.val = M_s_i := by
  simp [s_i_op_n_equiv]


def M_t_i_Z : ZMAT := !![
  2, 6, -3;
  -6, 3, 2;
  3, 2, 6;
]

def M_t_i : MAT := to_MAT M_t_i_Z
lemma mti_def : M_t_i = to_MAT M_t_i_Z := rfl


lemma mtinv_lem : M_t_i * M_t = Matrix.diagonal (fun _ : (Fin 3) ↦ (49:ℝ)) := by
  simp [M_t_i, M_t, M_t_Z, M_t_i_Z, Matrix.diagonal]
  rw [←to_MAT_mul]
  ext i j
  fin_cases i, j
  <;> simp
  <;> simp [to_MAT]

lemma mtinv_lem2 : M_t * M_t_i = Matrix.diagonal (fun _ : (Fin 3) ↦ (49:ℝ)) := by
  simp [M_t_i, M_t, M_t_Z, M_t_i_Z, Matrix.diagonal]
  rw [←to_MAT_mul]
  ext i j
  fin_cases i, j
  <;> simp
  <;> simp [to_MAT]

lemma t_i_op_n_equiv : t_i_op_n.val =  (7 :ℝ)⁻¹ • M_t_i := by
  simp [t_i_op_n]
  simp [Inv.inv]
  simp [star]
  simp [Matrix.transpose]
  simp [t_op_n]
  simp [M_t_normed]
  simp [M_t, M_t_i, to_MAT, M_t_Z, M_t_i_Z]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> rfl

lemma t_i_op_n_equiv_2 : (7:ℝ) • t_i_op_n.val = M_t_i := by
  simp [t_i_op_n_equiv]

-- The Sato Subgroup of SO3
def sato_generators : Set SO3 := {s_op_n, t_op_n}
def SATO : Subgroup SO3 := Subgroup.closure sato_generators


lemma s_mem : s_op_n ∈ SATO := by
  simp [SATO]
  apply Subgroup.mem_closure_of_mem
  simp [sato_generators]

lemma t_mem : t_op_n ∈ SATO := by
  simp [SATO]
  apply Subgroup.mem_closure_of_mem
  simp [sato_generators]

noncomputable def sato_s : SATO := ⟨s_op_n, s_mem⟩
noncomputable def sato_t : SATO := ⟨t_op_n, t_mem⟩

def sato_generators_ss : Set SATO := {sato_s, sato_t}
noncomputable def sato_fg3_iso_seed : Fin 2 → SATO := ![sato_s, sato_t]

noncomputable def to_sato : FG2 →* SATO := FreeGroup.lift sato_fg3_iso_seed

lemma to_sato_range : (to_sato).range = Subgroup.closure sato_generators_ss := by
  have lem : sato_generators_ss = Set.range sato_fg3_iso_seed := by
    simp [sato_generators_ss, sato_fg3_iso_seed]
    exact Set.pair_comm sato_s sato_t
  rw [lem]
  apply FreeGroup.range_lift_eq_closure


theorem to_sato_is_surjective : Function.Surjective to_sato := by
  rw [← MonoidHom.range_eq_top]

  rw [to_sato_range]
  have h : sato_generators_ss = ((↑) : SATO → SO3) ⁻¹' sato_generators := by
    ext x
    simp [sato_generators_ss, sato_generators, Set.mem_preimage]
    constructor
    · simp [sato_s, sato_t]
      rintro (rfl | rfl)
      · simp
      · simp
    · intro hx
      have : x.val ∈ sato_generators := hx
      cases hx with
      | inl h =>
        have : x = ⟨s_op_n, s_mem⟩ := Subtype.ext h
        left; exact this
      | inr h =>
        have : x = ⟨t_op_n, t_mem⟩ := Subtype.ext h
        right; exact this
  rw [h]
  exact Subgroup.closure_closure_coe_preimage


-- Some special sets of vectors involved in defining our special `Invariant` below.

def Vs : Set Z3_raw := {
  ![3,1,2],
  ![5,4,1],
  ![6,2,4]
}

def Vt : Set Z3_raw := {
  ![3,2,6],
  ![5,1,3],
  ![6,4,5]
}


def Vtinv : Set Z3_raw := {
  ![3,5,1],
  ![5,6,4],
  ![6,3,2]
}

def Vsinv : Set Z3_raw := {
  ![1,5,4],
  ![2,3,1],
  ![4,6,2]
}

lemma l1 : ∀v ∈ Vs ∪ Vt ∪ Vtinv,  mod7_Z (Matrix.mulVec M_s_Z v) ∈ Vs := by
  simp [M_s_Z]
  simp [Vs]
  rintro v ((inVs | inVt) | inVtinv)
  · rcases inVs with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]
  · rcases inVt with a | b | c
    · rw [a]
      simp
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]
  · rcases inVtinv with a | b | c
    · rw [a]
      simp
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]


lemma l2 : ∀v ∈ Vsinv ∪ Vt ∪ Vtinv, mod7_Z (Matrix.mulVec M_s_i_Z v) ∈ Vsinv := by
  simp [M_s_i_Z]
  simp [Vsinv]
  rintro v ((inVsinv | inVt) | inVtinv)
  · rcases inVsinv with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]
  · rcases inVt with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]
  · rcases inVtinv with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]


lemma l3 : ∀v ∈ Vt ∪ Vs ∪ Vsinv, mod7_Z (Matrix.mulVec M_t_Z v) ∈ Vt := by
  simp [M_t_Z]
  simp [Vt]
  rintro v ((inVt | inVs) | inVsinv)
  · rcases inVt with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]
  · rcases inVs with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]
  · rcases inVsinv with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]


lemma l4 : ∀v ∈ Vtinv ∪ Vs ∪ Vsinv, mod7_Z (Matrix.mulVec M_t_i_Z v) ∈ Vtinv := by
  simp [M_t_i_Z]
  simp [Vtinv]
  rintro v ((inVinv | inVs) | inVsinv)
  · rcases inVinv with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]
  · rcases inVs with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]
  · rcases inVsinv with a | b | c
    · rw [a]
      simp [mod7_Z]
    · rw [b]
      simp
      simp [mod7_Z]
    · rw [c]
      simp
      simp [mod7_Z]

set_option maxHeartbeats 1000000 in
-- theorem is slow
theorem to_sato_is_injective : Function.Injective to_sato := by
  apply (injective_iff_map_eq_one to_sato).mpr
  intro a
  contrapose!
  intro aneq1 image_is_one

  have wlog : ∃b: FG2, (b ≠ 1) ∧ (to_sato b = 1) ∧ (FreeGroup.toWord b).getLast? = some (0, true) :=
    wolog_zero to_sato a ⟨aneq1, image_is_one⟩

  obtain ⟨a2, a2_not_one, a2_image_one, a2_ends_with_sigma⟩ := wlog

  set w2 := FreeGroup.toWord a2 with w2_def
  have a2_eq_mk_w2: a2 = FreeGroup.mk w2 := FreeGroup.mk_toWord.symm
  set N := w2.length with N_def
  have Nnezero: N ≠ 0 := by
    by_contra isz
    rw [List.length_eq_zero_iff.mp isz] at a2_ends_with_sigma
    simp at a2_ends_with_sigma


  let Invariant (header: chartype) (op:ZMAT) : Prop :=

    let c1 := mod7_Z ((Matrix.col op 0))

    (header = (0, true) → c1 ∈ Vs) ∧
    (header = (1, true) → c1 ∈ Vt) ∧
    (header = (1, false) → c1 ∈ Vtinv) ∧
    (header = (0, false) → c1 ∈ Vsinv)

  set tp_list : List ZMAT := w2.map fun x => (
    match x with
    | (0, true) => M_s_Z
    | (0, false) => M_s_i_Z
    | (1, true) => M_t_Z
    | (1, false) => M_t_i_Z
  ) with tplist_def

  let trunc_prod (i: ℕ): ZMAT := List.prod ((w2.drop (N - 1 - i)).map fun x =>
    match x with
    | (0, true) => M_s_Z
    | (0, false) => M_s_i_Z
    | (1, true) => M_t_Z
    | (1, false) => M_t_i_Z
  )

  let DEFAULT := ((0:Fin 2), false)

  let header (i: ℕ) : chartype := w2.getD (N -i - 1) DEFAULT

  have claim : ∀ i : ℕ, (i < N) → Invariant (header i) (trunc_prod i) := by
    intro i i_le_N

    induction' i with i ih

    · have triv1: (trunc_prod 0) = M_s_Z := by
        simp [trunc_prod]

        rw [←tplist_def]
        simp [tp_list]

        have xl1: tp_list.length = N - 1 + 1 := by
          simp [tplist_def]
          omega

        have xl2: tp_list.getLast? = some M_s_Z := by
          simp [tp_list]
          left
          right
          exact a2_ends_with_sigma

        rw [drop_eq_last (N - 1) tp_list ⟨xl1, xl2⟩]
        simp

      have triv2: header 0 = (0, true) := by
        simp [header]
        rw [List.getLast?_eq_getElem?] at a2_ends_with_sigma
        simp [N]
        apply Option.getD_eq_iff.mpr
        left
        exact a2_ends_with_sigma

      rw [triv2]
      rw [triv1]
      simp [Invariant]
      simp [M_s_Z]
      simp only [Matrix.col_def]
      simp [Matrix.transpose]
      simp [Vs]
      right
      right
      ext i
      simp [mod7_Z]
    --

    simp [Invariant]
    let h := header (i + 1)
    let h_prev := header (i)
    let m7prev := mod7_Z (Matrix.col (trunc_prod ↑i) 0)

    have adj_lemma : ∀{i : Fin 2}, ∀{v : Bool}, h = (i, v) → (h_prev ≠ (i, not v)) := by
      intro j vt
      simp [h, h_prev]
      simp only [header]
      intro lhs
      intro bad
      let A:= w2.take (N - i - 2)
      let B:= w2.drop (N - i)
      let L2 := A ++ B
      let L3 := A ++ (j, vt) :: (j, not vt) :: B
      have same_lens : w2.length = L3.length :=  by

        simp [L3, A, B]
        have min1: N - i - 2 ≤ w2.length := by simp [N]; omega
        have min11: min (N - i - 2) w2.length = N - i - 2 := by simp [min1]
        simp [min11]
        rw [add_comm]
        nth_rewrite 1 [←add_zero w2.length]
        norm_num
        omega

      have w2_decomp: w2 = L3 := by

        simp [L3]
        simp [A]

        nth_rewrite 1 [←List.take_append_drop (N-i -2) w2]
        rw [List.append_cancel_left_eq]
        simp [B]
        nth_rewrite 1 [←List.cons_getElem_drop_succ]
        · nth_rewrite 1 [←List.cons_getElem_drop_succ]
          · simp
            constructor

            · have h_conv : w2.getD ((N - (i+ 1)) - 1) DEFAULT = w2[N - i - 2] := by
                rw [List.getD_eq_getElem?_getD, List.getD_getElem?]
                have ll :N - (i+1) - 1 < w2.length  := by simp [N] ; omega
                simp [ll]
                rfl

              rw [← h_conv]
              exact lhs

            constructor

            · have h_conv : w2.getD (N - i - 1) DEFAULT = w2[N - i - 2 + 1] := by
                rw [List.getD_eq_getElem?_getD, List.getD_getElem?]
                have ll :N - i - 1 < w2.length  := by simp [N] ; omega
                simp [ll]
                have eee : N -i - 2 + 1 = N - i - 1 := by omega
                simp [eee]

              rw [← h_conv]
              exact bad

            have lx :  N - i - 2 + 1 + 1 = N - i := by omega

            rw [lx]
          simp [N]
          omega

        simp [N]
        omega

      have w2_isreduced: FreeGroup.IsReduced w2 := by
        have sim: FreeGroup.IsReduced (FreeGroup.toWord a2) := FreeGroup.isReduced_toWord
        rwa [←w2_def] at sim

      have bb: FreeGroup.Red.Step w2 L2 := by
        rw [w2_decomp]
        have step: FreeGroup.Red.Step ((j, vt) :: (j, not vt) :: B) B :=
          FreeGroup.Red.Step.cons_not
        exact FreeGroup.Red.Step.append_left step
      have trouble:_:= FreeGroup.isReduced_iff_not_step.mp w2_isreduced
      exact (trouble L2) bb


    constructor
    · -- header = (0, true)
      intro lhs
      have lim1: h_prev ≠ (0, false) := adj_lemma lhs
      simp [h_prev] at lim1
      simp [Invariant] at ih

      have ihtrig := ih (by linarith [i_le_N])
      have prev_lem: m7prev ∈ Vs ∪ Vt ∪ Vtinv := by
        simp [m7prev]
        rcases (wopts h_prev) with a | b | c | d
        · simp [h_prev] at a
          left
          left
          exact ihtrig.left a
        · simp [h_prev] at b
          absurd lim1 b
          trivial
        · simp [h_prev] at c
          left
          right
          exact ihtrig.right.left c
        · simp [h_prev] at d
          right
          exact ihtrig.right.right.left d

      have red : mod7_Z (Matrix.col (trunc_prod (↑i + 1)) 0) =
          mod7_Z (Matrix.mulVec M_s_Z m7prev) := by
        have lem: trunc_prod (↑i + 1) = M_s_Z * trunc_prod ↑i := by
          simp [trunc_prod]

          let d : List MAT := (List.map (fun x ↦ sev_mat * ((bif x.2 then
            ((sato_fg3_iso_seed x.1):MAT) else ((sato_fg3_iso_seed x.1)⁻¹:MAT)))) w2)
          have simpler : d = (List.map (fun x ↦ sev_mat * ((bif x.2 then
            ((sato_fg3_iso_seed x.1):MAT) else ((sato_fg3_iso_seed x.1)⁻¹:MAT)))) w2) := rfl

          rw [←tplist_def]

          have lemm1: N - 1 - i = Nat.succ (Nat.pred (N - 1 - i)) :=  by
            have int0: N -1 -i ≠ 0 := by omega
            exact (Nat.succ_pred_eq_of_ne_zero  int0).symm

          set D := Nat.pred (N - 1 - i)  with ddef
          have pD2: N - 1 - (i+1) = D := by
            simp [D]
            omega
          rw [pD2, lemm1]

          have more: (List.drop D tp_list) = M_s_Z::(List.drop (D+1) tp_list):= by
            rw [List.drop_add_one_eq_tail_drop]
            set DD := List.drop D d with dddef
            apply List.eq_cons_of_mem_head?
            simp [header] at lhs
            have sm: N - (i + 1) - 1 = D := by omega
            have sm2: N - 1 -i - 1 = D := by omega
            rw [sm] at lhs
            simp [D]
            simp [tplist_def]
            left
            right
            rw [sm2]
            have more0:_:= Option.getD_eq_iff.mp lhs
            rcases more0 with L | R
            · exact L
            · have evenmore: _:= List.getElem?_eq_none_iff.mp R.left
              simp [D] at evenmore
              simp [N] at evenmore
              exfalso
              omega

          rw [more]
          rfl

        simp [m7prev]
        rw [mod_lemma_Z]
        rw [lem]
        rfl

      rw [red]
      exact l1 m7prev prev_lem
    · constructor
      · intro lhs
        -- header = (1, true)
        have lim1: h_prev ≠ (1, false) := adj_lemma lhs
        simp [h_prev] at lim1
        simp [Invariant] at ih

        have ihtrig := ih (by linarith [i_le_N])
        have prev_lem0: m7prev ∈ Vs ∪ Vt ∪ Vsinv := by
          simp [m7prev]
          rcases (wopts h_prev) with a | b | c | d
          · left
            left
            exact ihtrig.left a
          · simp [h_prev] at b
            right
            exact ihtrig.right.right.right b
          · simp [h_prev] at c
            left
            right
            exact ihtrig.right.left c
          · simp [h_prev] at d
            absurd lim1 d
            trivial
        have prev_lem: m7prev ∈ Vt ∪ Vs ∪ Vsinv := by rwa [Set.union_comm Vs Vt] at prev_lem0

        have red : mod7_Z (Matrix.col (trunc_prod (↑i + 1)) 0) =
            mod7_Z (Matrix.mulVec M_t_Z m7prev) := by
          have lem: trunc_prod (↑i + 1) = M_t_Z * trunc_prod ↑i := by
            simp [trunc_prod]
            rw [←tplist_def]

            have lemm1: N - 1 - i = Nat.succ (Nat.pred (N - 1 - i)) :=  by
              have int0: N -1 -i ≠ 0 := by omega
              exact (Nat.succ_pred_eq_of_ne_zero  int0).symm

            set D := Nat.pred (N - 1 - i)  with ddef
            have pD2: N - 1 - (i+1) = D := by
              simp [D]
              omega
            rw [pD2, lemm1]

            have more: (List.drop D tp_list) = M_t_Z::(List.drop (D+1) tp_list):= by
              rw [List.drop_add_one_eq_tail_drop]
              set DD := List.drop D tp_list with dddef
              apply List.eq_cons_of_mem_head?
              simp [header] at lhs
              have sm: N - (i + 1) - 1 = D := by omega
              have sm2: N - 1 -i - 1 = D := by omega
              rw [sm] at lhs
              simp [DD]
              simp [D]
              simp [tplist_def]
              right
              right
              rw [sm2]
              have more0:_:= Option.getD_eq_iff.mp lhs
              rcases more0 with L | R
              · exact L
              · have evenmore: _:= List.getElem?_eq_none_iff.mp R.left
                simp [D] at evenmore
                simp [N] at evenmore
                exfalso
                omega

            rw [more]
            rfl

          simp [m7prev]
          rw [mod_lemma_Z]
          rw [lem]
          rfl

        rw [red]
        exact l3 m7prev prev_lem
      · constructor
        · intro lhs
          -- header = (1, false)
          have lim1: h_prev ≠ (1, true) := adj_lemma lhs
          simp [h_prev] at lim1
          simp [Invariant] at ih

          have ihtrig := ih (by linarith [i_le_N])
          have prev_lem0: m7prev ∈ Vs ∪ Vsinv ∪ Vtinv:= by
            simp [m7prev]
            rcases (wopts h_prev) with a | b | c | d
            · left
              left
              exact ihtrig.left a
            · left
              right
              exact ihtrig.right.right.right b
            · simp [h_prev] at c
              absurd lim1 c
              trivial
            · right
              exact ihtrig.right.right.left d
          have prev_lem: m7prev ∈  Vtinv ∪ Vs ∪ Vsinv := by
            rw [Set.union_comm (Vs ∪ Vsinv) Vtinv] at prev_lem0
            rw [←Set.union_assoc] at prev_lem0
            exact prev_lem0

          have red : mod7_Z (Matrix.col (trunc_prod (↑i + 1)) 0) =
              mod7_Z (Matrix.mulVec M_t_i_Z m7prev) := by
            have lem: trunc_prod (↑i + 1) = M_t_i_Z * trunc_prod ↑i := by
              simp [trunc_prod]
              rw [←tplist_def]

              have lemm1: N - 1 - i = Nat.succ (Nat.pred (N - 1 - i)) :=  by
                have int0: N -1 -i ≠ 0 := by omega
                exact (Nat.succ_pred_eq_of_ne_zero  int0).symm

              set D := Nat.pred (N - 1 - i)  with ddef
              have pD2: N - 1 - (i+1) = D := by
                simp [D]
                omega
              rw [pD2, lemm1]

              have more: (List.drop D tp_list) = M_t_i_Z::(List.drop (D+1) tp_list):= by
                rw [List.drop_add_one_eq_tail_drop]
                set DD := List.drop D tp_list with dddef
                apply List.eq_cons_of_mem_head?
                simp [header] at lhs
                have sm: N - (i + 1) - 1 = D := by omega
                have sm2: N - 1 -i - 1 = D := by omega
                rw [sm] at lhs
                simp [DD]
                simp [D]
                simp [tp_list]
                right
                left
                rw [sm2]
                have more0:_:= Option.getD_eq_iff.mp lhs
                rcases more0 with L | R
                · exact L
                · have evenmore: _:= List.getElem?_eq_none_iff.mp R.left
                  simp [D] at evenmore
                  simp [N] at evenmore
                  exfalso
                  omega

              rw [more]
              rfl

            simp [m7prev]
            rw [mod_lemma_Z]
            rw [lem]
            rfl

          rw [red]
          exact l4 m7prev prev_lem
        · intro lhs
          -- header (i + 1) = (0, false)
          have lim1: h_prev ≠ (0, true) := adj_lemma lhs
          simp [h_prev] at lim1
          simp [Invariant] at ih

          have ihtrig := ih (by linarith [i_le_N])
          have prev_lem0: m7prev ∈ Vt ∪ Vsinv ∪ Vtinv:= by
            simp [m7prev]
            rcases (wopts h_prev) with a | b | c | d
            · absurd lim1 a
              trivial
            · left
              right
              exact ihtrig.right.right.right b
            · left
              left
              exact ihtrig.right.left c
            · right
              exact ihtrig.right.right.left d

          have prev_lem: m7prev ∈  Vsinv ∪ Vt ∪ Vtinv := by
            rw [Set.union_comm Vt Vsinv] at prev_lem0
            exact prev_lem0

          have red : mod7_Z (Matrix.col (trunc_prod (↑i + 1)) 0) =
              mod7_Z (Matrix.mulVec M_s_i_Z m7prev) := by
            have lem: trunc_prod (↑i + 1) = M_s_i_Z * trunc_prod ↑i := by
              simp [trunc_prod]
              rw [←tplist_def]

              have lemm1: N - 1 - i = Nat.succ (Nat.pred (N - 1 - i)) :=  by
                have int0: N -1 -i ≠ 0 := by omega
                exact (Nat.succ_pred_eq_of_ne_zero  int0).symm

              set D := Nat.pred (N - 1 - i)  with ddef
              have pD2: N - 1 - (i+1) = D := by
                simp [D]
                omega
              rw [pD2, lemm1]

              have more: (List.drop D tp_list) = M_s_i_Z::(List.drop (D+1) tp_list):= by
                rw [List.drop_add_one_eq_tail_drop]
                set DD := List.drop D tp_list with dddef
                apply List.eq_cons_of_mem_head?
                simp [header] at lhs
                have sm: N - (i + 1) - 1 = D := by omega
                have sm2: N - 1 -i - 1 = D := by omega
                rw [sm] at lhs
                simp [DD]
                simp [D]
                simp [tp_list]
                left
                left
                rw [sm2]
                have more0:_:= Option.getD_eq_iff.mp lhs
                rcases more0 with L | R
                · exact L
                · have evenmore: _:= List.getElem?_eq_none_iff.mp R.left
                  simp [D] at evenmore
                  simp [N] at evenmore
                  exfalso
                  omega

              rw [more]
              rfl

            simp [m7prev]
            rw [mod_lemma_Z]
            rw [lem]
            rfl

          rw [red]
          exact l2 m7prev prev_lem


  have last : Invariant (header (N-1)) (trunc_prod (N - 1)) := by
    apply claim (N-1)
    exact Nat.sub_one_lt Nnezero


  let pre_prod:= (w2.map fun x => ((cond x.2 (sato_fg3_iso_seed x.1) (sato_fg3_iso_seed x.1)⁻¹)))
  set pre_prod_MAT := (w2.map fun x => ((cond x.2 ((sato_fg3_iso_seed x.1):MAT)
    ((sato_fg3_iso_seed x.1):MAT)⁻¹))) with ppm_def

  have len_ppm : pre_prod_MAT.length = N := by
    simp [pre_prod_MAT]
    exact N_def.symm

  let my_prod:= List.prod (pre_prod)
  let my_prod_MAT:= List.prod (pre_prod_MAT)

  have case_image_is_my_prod : (to_sato a2) = my_prod := by
      simp [to_sato]
      rw [a2_eq_mk_w2]
      exact FreeGroup.lift_mk

  have case_image_is_my_prod_MAT : ((to_sato a2): MAT) = my_prod_MAT := by
    simp [case_image_is_my_prod]
    simp [my_prod, my_prod_MAT]
    apply congrArg List.prod
    simp [pre_prod, pre_prod_MAT]
    simp [sato_fg3_iso_seed]
    simp [sato_s, sato_t]
    constructor
    · intro lhs
      exact (so3_invs_coe s_op_n).symm
    intro lhs
    exact (so3_invs_coe t_op_n).symm


  have equal_prods: (sev_mat ^N) * my_prod_MAT = to_MAT (trunc_prod (N - 1)) := by

    simp [trunc_prod]
    rw [to_MAT_prod]
    --
    simp [my_prod_MAT]
    simp [sev_mat, sev_mat_Z]

    simp [to_MAT]
    have inter:_ := zip_lemma N pre_prod_MAT (7:ℝ) len_ppm
    rw [inter]

    simp [pre_prod_MAT]
    apply congrArg List.prod
    simp
    simp [sato_fg3_iso_seed]
    simp [sato_s, sato_t]
    constructor
    constructor
    · intro _
      rw [←mul_one (to_MAT M_s_i_Z)]
      have xyz: (1:MAT) = (s_op_n:MAT) * (s_op_n:MAT)⁻¹ := by
        rw [so3_invs_coe s_op_n]
        have cm: s_op_n.val * s_op_n⁻¹.val = (s_op_n * s_op_n⁻¹).val := rfl
        rw [cm]
        simp

      rw [xyz]
      rw [←mul_assoc]
      apply congrArg (fun M ↦ M * (s_op_n:MAT)⁻¹)
      rw [←msi_def]
      simp [s_op_n]
      simp [M_s_normed]
      rw [msinv_lem]
      norm_num
      rw [←Matrix.diagonal_smul]
      apply congrArg
      ext x
      simp
      norm_num
    · intro _
      rw [←mul_one (to_MAT M_s_Z)]
      have xyz: (1:MAT) = (s_op_n:MAT)⁻¹ * (s_op_n:MAT) := by
        rw [so3_invs_coe s_op_n]
        have cm: (s_op_n⁻¹).val * s_op_n.val = (s_op_n⁻¹ * s_op_n).val := rfl
        rw [cm]
        simp

      rw [xyz]
      rw [←mul_assoc]
      apply congrArg (fun M ↦ M * (s_op_n:MAT))
      rw [←ms_def]
      rw [so3_invs_coe s_op_n]
      rw [←s_i_op_n_def]
      rw [s_i_op_n_equiv]
      simp
      rw [msinv_lem2]
      norm_num
      rw [←Matrix.diagonal_smul]
      apply congrArg
      ext x
      simp
      norm_num
    constructor
    · intro _
      rw [←mul_one (to_MAT M_t_i_Z)]
      have xyz: (1:MAT) = (t_op_n:MAT) * (t_op_n:MAT)⁻¹ := by
        rw [so3_invs_coe t_op_n]
        have cm: t_op_n.val * t_op_n⁻¹.val = (t_op_n * t_op_n⁻¹).val := rfl
        rw [cm]
        simp

      rw [xyz]
      rw [←mul_assoc]
      apply congrArg (fun M ↦ M * (t_op_n⁻¹:MAT))
      rw [←mti_def]
      simp [t_op_n]
      simp [M_t_normed]
      rw [mtinv_lem]
      norm_num
      rw [←Matrix.diagonal_smul]
      apply congrArg
      ext x
      simp
      norm_num
    · intro _
      rw [←mul_one (to_MAT M_t_Z)]
      have xyz: (1:MAT) = (t_op_n:MAT)⁻¹ * (t_op_n:MAT) := by
        rw [so3_invs_coe t_op_n]
        have cm: t_op_n⁻¹.val * t_op_n.val = (t_op_n⁻¹ * t_op_n).val := rfl
        rw [cm]
        simp

      rw [xyz]
      rw [←mul_assoc]
      apply congrArg (fun M ↦ M * (t_op_n:MAT))
      rw [←mt_def]
      rw [so3_invs_coe t_op_n]
      rw [←t_i_op_n_def]
      rw [t_i_op_n_equiv]
      simp
      rw [mtinv_lem2]
      norm_num
      rw [←Matrix.diagonal_smul]
      apply congrArg
      ext x
      simp
      norm_num


  have thus: to_sato a2 ≠ (1: SATO) := by
    by_contra isid
    have uh : ((to_sato a2) : MAT) = 1 := by simp [isid]
    rw [uh] at case_image_is_my_prod_MAT

    rw [←case_image_is_my_prod_MAT] at equal_prods

    simp at equal_prods
    have weird1: sev_mat ^ N = to_MAT (trunc_prod (N-1)) := by exact equal_prods
    have weird: sev_mat_Z ^ N = (trunc_prod (N-1)) := by
      simp only [sev_mat] at weird1
      rw [←to_MAT_pow] at weird1
      apply to_MAT_inj
      exact weird1

    rw [← weird] at last
    simp [Invariant] at last


    rcases wopts (header (N-1)) with  c1 | c2 | c3 | c4
    · have bad1 : _ := last.left c1
      rw [sev_mat_Z_mod_is_zero_lemma N] at bad1
      · simp [Vs] at bad1
        · rcases bad1 with b1 | b2 | b3
          · have := congrArg (fun f ↦ f 0) b1
            simp at this
          · have := congrArg (fun f ↦ f 0) b2
            simp at this
          · have := congrArg (fun f ↦ f 0) b3
            simp at this
      exact Nnezero
    · have bad2 : _ := last.right.right.right c2
      rw [sev_mat_Z_mod_is_zero_lemma N] at bad2
      · simp [Vsinv] at bad2
        · rcases bad2 with b1 | b2 | b3
          · have := congrArg (fun f ↦ f 0) b1
            simp at this
          · have := congrArg (fun f ↦ f 0) b2
            simp at this
          · have := congrArg (fun f ↦ f 0) b3
            simp at this
      exact Nnezero
    · have bad3 : _ := last.right.left c3
      rw [sev_mat_Z_mod_is_zero_lemma N] at bad3
      · simp [Vt] at bad3
        · rcases bad3 with b1 | b2 | b3
          · have := congrArg (fun f ↦ f 0) b1
            simp at this
          · have := congrArg (fun f ↦ f 0) b2
            simp at this
          · have := congrArg (fun f ↦ f 0) b3
            simp at this
      exact Nnezero
    · have bad4 : _ := last.right.right.left c4
      rw [sev_mat_Z_mod_is_zero_lemma N] at bad4
      · simp [Vtinv] at bad4
        · rcases bad4 with b1 | b2 | b3
          · have := congrArg (fun f ↦ f 0) b1
            simp at this
          · have := congrArg (fun f ↦ f 0) b2
            simp at this
          · have := congrArg (fun f ↦ f 0) b3
            simp at this
      exact Nnezero

  exact thus a2_image_one


theorem to_sato_is_bijective : Function.Bijective to_sato :=
  ⟨to_sato_is_injective, to_sato_is_surjective⟩

noncomputable def iso_forward_equiv := Equiv.ofBijective to_sato to_sato_is_bijective

noncomputable def sato_fg3_iso : FG2 ≃* SATO := MulEquiv.mk' iso_forward_equiv to_sato.map_mul'

-- Finally some important instances
instance SATO_smul_R3 : SMul SATO R3 where
  smul g x := (g : SO3) • x


instance SATO_action_on_R3 : MulAction SATO R3 := inferInstance

lemma SATO_smul_def (g : SATO) (v : R3) :
  g • v = to_R3 (Matrix.mulVec (g.val : MAT) v.ofLp) := rfl
end TilleyBT

-- Adapted from BanachTarski/FixedPointLemma.lean.
namespace TilleyBT
/-- The goal of this module is just to prove
lemma fixed_lemma (g : SO3) : g≠1 →
  ({x ∈ S2 | g • x = x} = ∅ ∨ Nat.card ({x ∈ S2 | g • x = x}) = 2)
-/

-- Section Goal:
-- Define a module endomorphism corresponding to multiplication by
-- a matrix in SO(3).  Prove some lemmas about the characteristic polynomial.
noncomputable def ofLp_linear : R3 →ₗ[ℝ] R3_raw := (WithLp.linearEquiv 2 ℝ R3_raw).toLinearMap

noncomputable def to_R3_linear : R3_raw →ₗ[ℝ] R3 := (WithLp.linearEquiv 2 ℝ R3_raw).symm.toLinearMap


noncomputable def g_end_raw (g : SO3) : Module.End ℝ R3_raw := Matrix.toLin' g.val
noncomputable def g_end (g : SO3) : Module.End ℝ R3 :=
  to_R3_linear.comp ((g_end_raw g).comp ofLp_linear)

def kermap_raw (g : SO3) : R3_raw →ₗ[ℝ] R3_raw := Matrix.toLin' (g.val - 1)
noncomputable def kermap (g : SO3) : R3 →ₗ[ℝ] R3 :=
  to_R3_linear.comp ((kermap_raw g).comp ofLp_linear)

noncomputable def K (g : SO3) : Submodule ℝ R3 := LinearMap.ker (kermap g)

lemma same_char_0 (g : SO3) : LinearMap.charpoly (g_end g) = (g.val).charpoly := by
  let e := (WithLp.linearEquiv 2 ℝ R3_raw).symm
  have h_conj : g_end g = e.conj (g_end_raw g) := by
    simp [g_end, g_end_raw, LinearEquiv.conj_apply, e, to_R3_linear, ofLp_linear]
    rfl
  rw [h_conj]
  rw [LinearEquiv.charpoly_conj e (g_end_raw g)]
  rw [← Matrix.charpoly_toLin' g.val]
  simp [g_end_raw]

lemma mapMatrix_is_map (g : SO3) : Matrix.charpoly ((algebraMap ℝ ℂ).mapMatrix g.val) =
  Matrix.charpoly (g.val.map (algebraMap ℝ ℂ)) := by
  rfl

noncomputable def as_complex (M : MAT) : Matrix (Fin 3) (Fin 3) ℂ := (algebraMap ℝ ℂ).mapMatrix M

noncomputable def cpoly (g : SO3) := Matrix.charpoly (as_complex g.val)


lemma same_char (g : SO3) : (LinearMap.charpoly (g_end g)).map (algebraMap ℝ ℂ) = cpoly g := by
  simp [cpoly]

  simp only [as_complex]
  rw [mapMatrix_is_map]
  rw [Matrix.charpoly_map]
  apply congrArg
  exact same_char_0 g

lemma cpoly_coef_real (g : SO3) : ∀i: ℕ, ∃x: ℝ, x = (cpoly g).coeff i := by
  intro i
  rw [←same_char g]
  use (LinearMap.charpoly (g_end g)).coeff i
  rw [Polynomial.coeff_map]
  simp


lemma det_as_prod (g : SO3) : (cpoly g).roots.prod = 1 := by
  have l1:(as_complex (g.val)).det = (cpoly g).roots.prod  := by
    apply Matrix.det_eq_prod_roots_charpoly
  have l3: (g.val).det = 1 := by
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).right
  have l4 : (as_complex (g.val)).det = 1:= by
    simp only [as_complex]
    rw [←RingHom.map_det]
    rw [l3]
    simp

  exact Eq.trans l1.symm l4

lemma charpoly_deg_3 (g : SO3) : (cpoly g).degree = 3 := by
  simp [cpoly]


lemma charpoly_natdeg_3 (g : SO3) : (cpoly g).natDegree = 3 := by
  simp [cpoly]

lemma num_roots_eq_deg (g : SO3) : (cpoly g).roots.card = (cpoly g).natDegree := by
  apply IsAlgClosed.card_roots_eq_natDegree

lemma num_roots_eq_3 (g : SO3) : (cpoly g).roots.card = 3 := by
  rw [num_roots_eq_deg]
  exact charpoly_natdeg_3 g

abbrev C3 := Matrix (Fin 3) (Fin 3) ℂ

open scoped Matrix.Norms.L2Operator
lemma eig_norms (g : SO3) (z : ℂ) : z ∈ (cpoly g).roots → ‖z‖ = 1 := by
  intro lhs
  have isrt: Polynomial.IsRoot (cpoly g) z := by
    apply Polynomial.isRoot_of_mem_roots
    exact lhs

  have this1: z ∈ spectrum ℂ (as_complex g.val) := Matrix.mem_spectrum_of_isRoot_charpoly isrt
  have gunitary: (as_complex g.val) ∈ unitary C3 := by
    apply Unitary.mem_iff.mpr
    have gprop := g.prop
    simp only [SO3] at gprop
    have other := Matrix.mem_specialOrthogonalGroup_iff.mp gprop
    have orth_mem1 := other.left
    have orth_mem2 := other.left
    rw [Matrix.mem_orthogonalGroup_iff] at orth_mem1
    rw [Matrix.mem_orthogonalGroup_iff'] at orth_mem2
    have conjTranspose_eq_transpose :
      (as_complex g.val).conjTranspose = Matrix.transpose (as_complex g.val) := by
      simp only [as_complex, Matrix.conjTranspose, RingHom.mapMatrix_apply]
      ext i j
      simp [Matrix.transpose]
    have mapMatrix_transpose : Matrix.transpose ((algebraMap ℝ ℂ).mapMatrix g.val) =
        (algebraMap ℝ ℂ).mapMatrix (g.val.transpose) := by
        ext i j
        simp [RingHom.mapMatrix_apply, Matrix.transpose]
    constructor
    · rw [Matrix.star_eq_conjTranspose]
      rw [conjTranspose_eq_transpose]
      simp only [as_complex]
      rw [mapMatrix_transpose]
      simp only [RingHom.mapMatrix_apply]
      rw [←Matrix.map_mul]
      have : (1 : MAT).map (algebraMap ℝ ℂ) = (1:C3) := by
        ext i j
        simp [Matrix.one_apply]
        split_ifs <;> simp
      rw [←this, orth_mem2]
    · rw [Matrix.star_eq_conjTranspose]
      rw [conjTranspose_eq_transpose]
      simp only [as_complex]
      rw [mapMatrix_transpose]
      simp only [RingHom.mapMatrix_apply]
      rw [←Matrix.map_mul]
      have : (1 : MAT).map (algebraMap ℝ ℂ) = (1:C3) := by
        ext i j
        simp [Matrix.one_apply]
        split_ifs <;> simp
      rw [←this, orth_mem1]


  have : z ∈ Metric.sphere (0:ℂ) 1 := spectrum.subset_circle_of_unitary gunitary this1
  simp [Metric.sphere] at this
  exact this


open ComplexConjugate
def CONJ : ℂ →+* ℂ := conj


lemma flem (g : SO3) : z ∈ (cpoly g).roots → z = CONJ z → (z = 1 ∨ z = -1) := by
  intro lhs lhs2
  simp [CONJ] at lhs2
  symm at lhs2
  have :_:= Complex.conj_eq_iff_real.mp lhs2
  obtain ⟨r, pr⟩ :=  this
  have normone: ‖z‖ = 1    := eig_norms g z lhs
  rw [pr] at normone
  simp at normone
  rw [pr]
  rcases abs_cases r with c1 | c2
  · left
    rw [←c1.left]
    simp [normone]
  · right
    rw [←neg_eq_iff_eq_neg]
    rw [c2.left] at normone
    apply Complex.ext
    · simp [normone]
    · simp

lemma flem2 (g : SO3) : z ∈ (cpoly g).roots → (z ≠ 1 ∧ z ≠ -1) → (z ≠ CONJ z) := by
  intro lhs lhs2
  by_contra are_eq
  have :_:= flem g lhs are_eq
  tauto


lemma conj_roots (g : SO3) : (cpoly g).roots = (cpoly g).roots.map CONJ := by
  have l0: cpoly g = (cpoly g).map CONJ := by
    ext i
    simp
    obtain ⟨x, px⟩ := cpoly_coef_real g i
    rw [←px]
    simp [CONJ]

  have l1: (cpoly g).roots = ((cpoly g).map CONJ).roots := by nth_rewrite 1 [l0]; rfl
  have l2: (cpoly g).roots.map CONJ = ((cpoly g).map CONJ).roots  := by
    have deglem :_:= charpoly_natdeg_3 g
    apply Polynomial.roots_map_of_map_ne_zero_of_card_eq_natDegree
    · simp
      by_contra bad
      rw [bad] at deglem
      simp at deglem
    · exact num_roots_eq_deg g

  exact Eq.trans l1 l2.symm

lemma conj_roots_2 (g : SO3) (z : ℂ) : z ∈ (cpoly g).roots → CONJ z ∈ (cpoly g).roots := by
  intro lhs
  have so :CONJ z ∈(cpoly g).roots.map CONJ := by
    apply Multiset.mem_map.mpr
    use z
  rwa [conj_roots]

--theorem count_map_eq_count' [DecidableEq β] (f : α → β) (s : Multiset α)
--    (hf : Function.Injective f) (x : α) : (s.map f).count (f x) = s.count x := by

lemma conj_roots_3 (g : SO3) (z : ℂ) :
  (cpoly g).roots.count z = (cpoly g).roots.count (CONJ z) := by
    set R:= (cpoly g).roots with R_def
    have tmp: (R.map CONJ).count (CONJ z) = R.count z := by
      apply Multiset.count_map_eq_count'
      simp [CONJ]
      exact RingHom.injective (starRingEnd ℂ)
    rw [←tmp]
    apply congrArg
    exact Eq.symm (conj_roots g)


lemma conj_roots_4 (g : SO3) : z ∈ (cpoly g).roots → (z ≠ 1 ∧ z ≠ -1) →
  ((cpoly g).roots.count z = 1) := by


  let P := fun w ↦ w = (z : ℂ) ∨ w = CONJ z
  set S:= (cpoly g).roots with Sdef

  intro zin notones
  by_contra  bad
  have bnd: Multiset.count z S ≥ 2 := by
    have c1: Multiset.count z S ≠ 0 := by
      simp only [S]
      apply mt Multiset.count_eq_zero.mp
      by_contra bad
      exact bad zin

    have c2: Multiset.count z S ≠ 1 := by exact bad
    omega

  have bndcnj: Multiset.count (CONJ z) S ≥ 2 := by
    rw [←conj_roots_3]
    exact bnd
  have a1: Multiset.card (Multiset.filter P S) ≤ Multiset.card S := by
    apply Multiset.card_le_card
    simp

  let Pconj := fun w ↦ w = (z : ℂ) ∧ w = CONJ z
  have a6:  Multiset.filter (· = z) S + Multiset.filter (· = CONJ z) S =
    Multiset.filter P S + Multiset.filter Pconj S := by
    simp [P, Pconj]
    exact Multiset.filter_add_filter (· = z) (· = CONJ z) S

  have a7:  Multiset.filter P S = Multiset.filter (· = z) S + Multiset.filter (· = CONJ z) S := by
    have a71: Multiset.filter Pconj S = 0 := by
      simp [Pconj]
      intro a lhs1 lhs2
      rw [lhs2]
      apply flem2 g zin notones
    rw [a71] at a6
    simp at a6
    symm at a6
    exact a6

  have a8 : Multiset.card (Multiset.filter P S) ≥ 4 := by
    rw [a7]
    rw [Multiset.card_add]
    have yy1: Multiset.filter (fun x ↦ x = z) S = Multiset.filter (fun x ↦ z = x) S := by
      apply Multiset.filter_congr
      intro x lhs
      tauto
    have yy2: Multiset.filter (fun x ↦ x = CONJ z) S = Multiset.filter (fun x ↦ CONJ z = x) S := by
      apply Multiset.filter_congr
      intro x lhs
      tauto
    rw [yy1, yy2]
    rw [←Multiset.count_eq_card_filter_eq]
    rw [←Multiset.count_eq_card_filter_eq]
    linarith


  have := le_trans a8  a1
  rw [num_roots_eq_3] at this
  simp at this




lemma conj_mul_roots (g : SO3) : z ∈ (cpoly g).roots → z * CONJ z = 1 := by
  intro lhs
  simp [CONJ]
  rw [Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq]
  simp
  left
  exact eig_norms g z lhs


lemma cast_root_mult1 (g : SO3) : Polynomial.rootMultiplicity (1 : ℝ) (g.val).charpoly =
  Polynomial.rootMultiplicity (1 : ℂ) (Polynomial.map (algebraMap ℝ ℂ) (g.val).charpoly) := by
  have inmap: Function.Injective (algebraMap ℝ ℂ) := by
    exact RCLike.ofReal_injective
  rw  [Polynomial.eq_rootMultiplicity_map inmap (1:ℝ)]
  simp


open Polynomial
lemma same_mult (g : SO3) : rootMultiplicity 1 (LinearMap.charpoly (g_end g)) =
  rootMultiplicity 1 (map (algebraMap ℝ ℂ) (LinearMap.charpoly (g_end g))) := by
  rw [same_char]
  simp [cpoly]
  simp only [as_complex]
  rw [mapMatrix_is_map]
  rw [Matrix.charpoly_map]
  rw [same_char_0]
  exact cast_root_mult1 g



set_option maxHeartbeats 1000000 in
-- Lemma is slow
lemma idlem (g : SO3) : (cpoly g).roots.count 1 = 3 → g = 1 := by
-- Thanks to Li Xuanji for contributing this part of the fixed-point proof.

-- Note:  a more transparent approach would be to use the approach started in
-- commit 105f952164c26d7b4c79cd1c1bd5b629f9e593ce where we try to show that
-- the eigenspace of 1 is top.  It will relies on a theorem like

--lemma star_normal_maxGenEigenspace_eq_eigenspace
-- {A: Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
-- {f: Module.End ℂ A} (hf: IsStarNormal f) {k: ℂ}:
--    f.maxGenEigenspace k = f.eigenspace k
-- which you can find at
-- https://github.com/Aaron1011/mathlib4/blob/1a06f50ee097ae52bafb8cf4d0c683b0a64b8078/Mathlib/Analysis/Matrix/StarNormalEigen.lean#L140

-- Unfortunately I could not get a invocation of this lemma to terminate
-- (I tried up to 3million heartbeats)
-- Also I was having trouble distrbibuting star
-- over the composition that is g_end (:= to_R3_linear.comp ((g_end_raw g).comp ofLp_linear))
-- (since two of these factors are not endomorphisms).
-- I'm sure this is ignorance on my part and I may return to it one day.


  -- Since the only real roots of $P_g$ are $\pm 1$, and $P_g$ has three roots,
  -- they must all be $1$. Hence, $g$ is the identity matrix.
  have h_roots : (Matrix.charpoly (as_complex g.val)).roots = {1, 1, 1} → g = 1 := by
    have h_roots : (Matrix.charpoly (as_complex g.val)).roots = {1, 1, 1} →
      Matrix.charpoly (as_complex g.val) = (Polynomial.X - Polynomial.C 1) ^ 3 := by
      intro h_roots
      have h_poly : (Matrix.charpoly (as_complex g.val)).roots = {1, 1, 1} := by
        exact h_roots;
      rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (show Polynomial.Monic (Matrix.charpoly (as_complex g.val)) from ?_)];
      · norm_num [ h_poly ];
        ring;
      · aesop;
      · exact Matrix.charpoly_monic _;
    intro h; specialize h_roots h; simp_all +decide [ Matrix.charpoly, Matrix.det_fin_three ] ;
    -- By comparing coefficients, we can see that $g$ must be the identity matrix.
    have h_coeff : ∀ i j, (g.val i j : ℂ) = if i = j then 1 else 0 := by
      -- By comparing coefficients of $X^2$ on both sides of the equation,
      -- we can derive that the sum of the diagonal elements of $g$ must be 3.
      have h_diag_sum : (g.val 0 0 : ℂ) + (g.val 1 1 : ℂ) + (g.val 2 2 : ℂ) = 3 := by
        have h₁ := congr_arg (Polynomial.eval 0) h_roots
        have h₂ := congr_arg (Polynomial.eval 1) h_roots
        have h₃ := congr_arg (Polynomial.eval (-1)) h_roots
        norm_num [Complex.ext_iff] at *
        linarith!
      -- Since $g$ is orthogonal, we have $g^T g = I$.
      have h_orthogonal : (g.val.transpose * g.val : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
        rw [← Matrix.mem_orthogonalGroup_iff']; exact g.property.1
      -- Since $g$ is orthogonal, we have $g^T g = I$.
      -- Therefore, the sum of the squares of the entries in each row is 1.
      have h_row_squares : ∀ i, (g.val i 0 : ℝ)^2 + (g.val i 1 : ℝ)^2 + (g.val i 2 : ℝ)^2 = 1 := by
        intro i
        have := congr_fun (congr_fun h_orthogonal i) i
        simp_all +decide [Matrix.mul_apply, Fin.sum_univ_three]
        have := congr_fun (congr_fun
          (show (g.val * g.val.transpose : Matrix (Fin 3) (Fin 3) ℝ) = 1 from
            by rw [← Matrix.mem_orthogonalGroup_iff]; exact g.property.1) i) i
        simp_all +decide [Matrix.mul_apply, Fin.sum_univ_three]
        ring_nf at *
        aesop
      -- Since the sum of the squares of the entries in each row is 1
      -- and the sum of the diagonal elements is 3, each diagonal element must be 1.
      -- Porting note: `refine'` needed here instead of `refine` due to placeholder synthesis
      have h_diag_one : ∀ i, (g.val i i : ℝ) = 1 := by
        norm_cast at *; simp_all +decide [ Fin.forall_fin_succ ] ;
        refine' ⟨_, _, _⟩
        <;> nlinarith only [h_diag_sum, h_row_squares,
          sq_nonneg ((g.val 0 0 : ℝ) - 1), sq_nonneg ((g.val 1 1 : ℝ) - 1),
          sq_nonneg ((g.val 2 2 : ℝ) - 1)]
      simp_all +decide [ Fin.forall_fin_succ ];
      exact ⟨⟨by nlinarith only [h_row_squares.1],
        by nlinarith only [h_row_squares.1]⟩,
        ⟨by nlinarith only [h_row_squares.2.1],
        by nlinarith only [h_row_squares.2.1]⟩,
        by nlinarith only [h_row_squares.2.2],
        by nlinarith only [h_row_squares.2.2]⟩
    ext i j; specialize h_coeff i j; aesop;
  -- Since the polynomial is of degree 3, if 1 is a root with multiplicity 3,
  -- then the polynomial must be $(x-1)^3$.
  have h_poly_form : (Matrix.charpoly (as_complex g.val)).roots = {1, 1, 1} ↔
    Multiset.count 1 (Matrix.charpoly (as_complex g.val)).roots = 3 := by
    have h_poly_form : (Matrix.charpoly (as_complex g.val)).degree = 3 := by
      simp +decide [ Matrix.charpoly_degree_eq_dim ];
    -- Since the polynomial is of degree 3, if 1 is a root with multiplicity 3,
    -- then the polynomial must be $(x-1)^3$. Hence, the roots must be exactly {1, 1, 1}.
    have h_poly_form : (Matrix.charpoly (as_complex g.val)).roots = {1, 1, 1} ↔
      Multiset.count 1 (Matrix.charpoly (as_complex g.val)).roots = 3 := by
      have h_poly_form : (Matrix.charpoly (as_complex g.val)).roots = {1, 1, 1} →
        Multiset.count 1 (Matrix.charpoly (as_complex g.val)).roots = 3 := by
        aesop
      have h_poly_form' : Multiset.count 1 (Matrix.charpoly (as_complex g.val)).roots = 3 →
        (Matrix.charpoly (as_complex g.val)).roots = {1, 1, 1} := by
        intro h_count
        have h_poly_form' : Multiset.card (Matrix.charpoly (as_complex g.val)).roots = 3 := by
          have h_poly_form' : Multiset.card (Matrix.charpoly (as_complex g.val)).roots ≤ 3 := by
            exact le_trans ( Polynomial.card_roots' _ )
              ( Polynomial.natDegree_le_of_degree_le <| le_of_eq ‹_› );
          exact le_antisymm h_poly_form' (
            by linarith [ Multiset.count_le_card 1 (
                Matrix.charpoly ( as_complex g.val ) |> Polynomial.roots
              ) ]
            );
        have h_poly_form' : ∀ x ∈ (Matrix.charpoly (as_complex g.val)).roots, x = 1 := by
          intro x hx; contrapose! h_count; simp_all +decide ;
          have h_poly_form' :
            Polynomial.rootMultiplicity 1 (Matrix.charpoly (as_complex g.val)) +
            Polynomial.rootMultiplicity x (Matrix.charpoly (as_complex g.val)) ≤ 3 := by
            have h_poly_form' :
              Polynomial.rootMultiplicity 1 (Matrix.charpoly (as_complex g.val)) +
              Polynomial.rootMultiplicity x (Matrix.charpoly (as_complex g.val)) ≤
              Multiset.card (Matrix.charpoly (as_complex g.val)).roots := by
              have h_poly_form' :
                Polynomial.rootMultiplicity 1 (Matrix.charpoly (as_complex g.val)) +
                Polynomial.rootMultiplicity x (Matrix.charpoly (as_complex g.val)) ≤
                Multiset.card (Multiset.filter (fun y => y = 1)
                  (Matrix.charpoly (as_complex g.val)).roots) +
                Multiset.card (Multiset.filter (fun y => y = x)
                  (Matrix.charpoly (as_complex g.val)).roots) := by
                rw [ Multiset.filter_eq', Multiset.filter_eq' ] ; aesop;
              refine le_trans h_poly_form' ?_;
              rw [← Multiset.card_add]
              exact Multiset.card_le_card <| Multiset.le_iff_count.mpr fun y => by
                by_cases hy : y = 1 <;> by_cases hy' : y = x <;> aesop
            linarith;
          linarith [show Polynomial.rootMultiplicity x
            (Matrix.charpoly (as_complex g.val)) > 0 from
            Nat.pos_of_ne_zero (by aesop)]
        exact Multiset.eq_replicate.mpr ⟨ by assumption, h_poly_form' ⟩
      exact ⟨h_poly_form, h_poly_form'⟩;
    exact h_poly_form;
  exact fun h => h_roots <| h_poly_form.mpr h



lemma tight_space_lemma (g : SO3) :
  ((cpoly g).roots.count 1 ) + ((cpoly g).roots.count (-1))  ≥ 2
  →
  ∀w ∈ (cpoly g).roots, w = 1 ∨ w = -1 := by
  intro lhs
  by_contra other
  rw [not_forall] at other
  obtain ⟨w, pw⟩ := other
  rw [_root_.not_imp] at pw
  let P := fun w ↦ w = ((1 : ℂ)) ∨ w = -1
  --theorem filter_add_not (s : Multiset α) : filter p s + filter (fun a => ¬p a) s = s := by
  set S:= (cpoly g).roots with Sdef
  have a1 : Multiset.filter P S + Multiset.filter (fun a ↦ ¬P a) S = S :=
    Multiset.filter_add_not P S
  have a2: Multiset.card (Multiset.filter P S + Multiset.filter (fun a ↦ ¬P a) S)  =
    Multiset.card (Multiset.filter P S) + Multiset.card (Multiset.filter (fun a ↦ ¬P a) S) := by
    apply Multiset.card_add
  have a3: Multiset.card S =
    Multiset.card (Multiset.filter P S) +
    Multiset.card (Multiset.filter (fun a ↦ ¬P a) S) := by
    nth_rewrite 1 [←a1]
    exact a2
  let Pconj := fun w ↦ w = ((1 : ℂ)) ∧ w = -1
  have a6:  Multiset.filter (· = 1) S + Multiset.filter (· = -1) S =
    Multiset.filter P S + Multiset.filter Pconj S := by
    simp [P, Pconj]
    exact Multiset.filter_add_filter (· = 1) (· = -1) S

  have a7:  Multiset.filter P S = Multiset.filter (· = 1) S + Multiset.filter (· = -1) S := by
    have a71: Multiset.filter Pconj S = 0 := by
      simp [Pconj]
      intro a lhs1 lhs2
      rw [lhs2]
      norm_num

    rw [a71] at a6
    simp at a6
    symm at a6
    exact a6



  have a4: Multiset.card (Multiset.filter P S) ≥ 2  := by
    apply congrArg Multiset.card at a7
    simp at a7
    nth_rewrite 2 [←Multiset.countP_eq_card_filter] at a7
    nth_rewrite 2 [←Multiset.countP_eq_card_filter] at a7
    have a41 : Multiset.countP (fun x ↦ x = 1) S = Multiset.count 1 S  := by
      simp [Multiset.count]
      apply Multiset.countP_congr Sdef
      intro x _
      norm_num
      tauto

    have a42 : Multiset.countP (fun x ↦ x = -1) S = Multiset.count (-1) S  := by
      simp [Multiset.count]
      apply Multiset.countP_congr Sdef
      intro x _
      norm_num
      tauto

    rw [a41, a42] at a7
    rw [a7]
    exact lhs

  have a5: Multiset.card (Multiset.filter (fun a ↦ ¬P a) S) ≥ 2  := by
    have a51 : [w, CONJ w] ≤ Multiset.filter (fun a ↦ ¬P a) S  := by
      apply Multiset.le_iff_count.mpr
      intro a
      simp
      --have : List.count w [w, CONJ w] = 1

      have nodup: [w, CONJ w].Nodup := by
        simp
        apply flem2 g
        · exact pw.left
        · exact (not_or.mp pw.right)


      have a511: List.count w [w, CONJ w] = 1:= by
        apply List.count_eq_one_of_mem nodup
        simp


      have a512: List.count (CONJ w) [w, CONJ w] = 1:= by
        apply List.count_eq_one_of_mem nodup
        simp

      rcases (em (a = w)) with aw1 | aw2
      · rw [aw1]
        rw [a511]
        apply Multiset.one_le_count_iff_mem.mpr
        simp
        constructor
        · exact pw.left
        · simp [P]
          exact (not_or.mp pw.right)

      rcases (em (a = CONJ w)) with acw1 | acw2
      · rw [acw1]
        rw [a512]
        apply Multiset.one_le_count_iff_mem.mpr
        simp
        constructor
        · exact conj_roots_2 g w pw.left
        · simp [P]
          constructor
          · by_contra bad
            apply congrArg CONJ at bad
            simp [CONJ] at bad
            exact pw.right (Or.inl bad)
          · by_contra bad
            apply congrArg CONJ at bad
            simp [CONJ] at bad
            exact pw.right (Or.inr bad)
      · have bb:List.count a [w, CONJ w] = 0 := by
          apply List.count_eq_zero.mpr
          simp
          constructor
          · exact aw2
          · exact acw2
        rw [bb]
        simp


    have a52: _:= Multiset.card_le_card a51
    simp at a52
    exact a52

  have a6: Multiset.card S ≥ 4 := by linarith
  simp only  [S] at a6
  rw [num_roots_eq_3] at a6
  simp at a6



lemma tight_space_lemma_2 (g : SO3) :
  ((cpoly g).roots.count 1 ) + ((cpoly g).roots.count (-1))  ≥ 2
  →
  ((cpoly g).roots.count 1 ) + ((cpoly g).roots.count (-1))  = 3 := by
  set S:= (cpoly g).roots with Sdef
  set P := fun w ↦ w = ((1 : ℂ)) ∨ w = -1 with Pdef
  intro lhs
  --Multiset.filter_eq_self.{u_1} {α : Type u_1} {p : α → Prop} [DecidablePred p] {s : Multiset α} :
  --Multiset.filter p s = s ↔ ∀ a ∈ s, p a
  have b1: Multiset.filter P S = S := by
    apply Multiset.filter_eq_self.mpr
    exact tight_space_lemma g lhs

  let Pconj := fun w ↦ w = ((1 : ℂ)) ∧ w = -1
  have a6:  Multiset.filter (· = 1) S + Multiset.filter (· = -1) S =
    Multiset.filter P S + Multiset.filter Pconj S := by
    simp [P, Pconj]
    exact Multiset.filter_add_filter (· = 1) (· = -1) S

  have a7:  Multiset.filter P S = Multiset.filter (· = 1) S + Multiset.filter (· = -1) S := by
    have a71: Multiset.filter Pconj S = 0 := by
      simp [Pconj]
      intro a lhs1 lhs2
      rw [lhs2]
      norm_num

    rw [a71] at a6
    simp at a6
    symm at a6
    exact a6

  have a41 : Multiset.countP (fun x ↦ x = 1) S = Multiset.count 1 S  := by
    simp [Multiset.count]
    apply Multiset.countP_congr Sdef
    intro x _
    norm_num
    tauto

  have a42 : Multiset.countP (fun x ↦ x = -1) S = Multiset.count (-1) S  := by
    simp [Multiset.count]
    apply Multiset.countP_congr Sdef
    intro x _
    norm_num
    tauto

  have : Multiset.card S = Multiset.count 1 S + Multiset.count (-1) S  := by
    nth_rewrite 1 [←b1, ←a41, ←a42]
    rw [a7]
    rw [Multiset.card_add]
    rw [Multiset.countP_eq_card_filter]
    rw [Multiset.countP_eq_card_filter]



  simp only [S] at this
  rw [num_roots_eq_3] at this
  symm
  exact this

lemma spec_lem (g : SO3) : g ≠ 1 → ((cpoly g).roots.count 1) = 1 := by

  intro gnotone
  let count := (cpoly g).roots.count 1
  have count_le_card : count ≤ 3 := by
    rw [←num_roots_eq_3]
    apply Multiset.count_le_card

  by_contra bad
  rcases (em (count = 3)) with (eq3 | neq3)
  · exact gnotone ((idlem g) eq3)
  have count_ne1: count ≠ 1 := by
    by_contra countone
    simp only [count] at countone
    exact bad countone
  let mcount := (cpoly g).roots.count (-1)
  have mcount_le_card : (mcount ≤ 3) := by
    rw [←num_roots_eq_3]
    apply Multiset.count_le_card
  rcases (em (mcount = 3)) with (meq3 | mneq3)
  · have : (cpoly g).roots.prod = -1 := by
      have const: (cpoly g).roots = Multiset.ofList [-1,-1,-1] := by
        have that:mcount = (cpoly g).roots.card := by
          rwa [num_roots_eq_3]
        have :_:=  Multiset.count_eq_card.mp that
        apply Multiset.ext.mpr
        intro a
        rcases (em (a ∈ (cpoly g).roots)) with isroot | notroot
        · have is_m1 :_ := this a isroot
          rw [←is_m1]
          simp [mcount] at meq3
          simp
          exact meq3
        · have : Multiset.count a (cpoly g).roots = 0 := Multiset.count_eq_zero.mpr notroot
          rw [this]
          simp
          symm
          apply List.count_eq_zero.mpr
          by_contra inconst
          simp at inconst
          rw [inconst] at notroot
          have :_ :=Multiset.count_eq_zero.mpr notroot
          simp only [mcount] at meq3
          rw [this] at meq3
          norm_num at meq3
      rw [const]
      simp
    rw [det_as_prod g] at this
    norm_num at this
  --
  have mnottwo: mcount ≠ 2 := by
    by_contra mistwo
    have contrabad: ((cpoly g).roots.count 1) = 1 := by
      have : Multiset.count 1 (cpoly g).roots + Multiset.count (-1) (cpoly g).roots = 3 := by
        apply tight_space_lemma_2 g
        simp only [mcount] at mistwo
        rw [mistwo]
        simp
      simp only [mcount] at mistwo
      rw [mistwo] at this
      simp at this
      simp
      exact this
    exact bad contrabad
    --
  have mnotone: mcount ≠ 1 := by
    by_contra misone
    have negdet: (cpoly g).roots.prod = -1 := by
      rcases (em ((cpoly g).roots.count 1 ≥ 1)) with d1 | d2
      · have css: ∀w ∈ (cpoly g).roots, w = 1 ∨ w = -1 := by
          apply tight_space_lemma g
          simp only [mcount] at misone
          rw [misone]
          simp
          simp at d1
          exact d1
        have css2: Multiset.count 1 (cpoly g).roots + Multiset.count (-1) (cpoly g).roots = 3 := by
          apply tight_space_lemma_2 g
          simp only [mcount] at misone
          rw [misone]
          simp
          simp at d1
          exact d1
        simp only [mcount] at misone
        rw [misone] at css2
        simp at css2
        have form : (cpoly g).roots = Multiset.ofList [-1, 1, 1] := by
          have form_le : (cpoly g).roots ≤ Multiset.ofList [-1, 1, 1]  := by
            apply Multiset.le_iff_count.mpr
            intro a
            rcases (em (a ∈ (cpoly g).roots)) with isroot | notroot
            · rcases css a isroot with e1 | e2
              · rw [e1]
                simp
                rw [css2]
                norm_num
              · rw [e2]
                rw [misone]
                norm_num
            · have :_ := Multiset.count_eq_zero_of_notMem notroot
              rw [this]
              norm_num

          apply Multiset.eq_of_le_of_card_le form_le
          simp
          rw [num_roots_eq_3 g]

        rw [form]
        simp
      --
      have this: Multiset.count 1 (cpoly g).roots  = 0:= by
        linarith
      let cset := {x:ℂ | x ∈ (cpoly g).roots  ∧ (x ≠ 1  ∧ x ≠ -1)}
      have ne : ∃ z, z ∈ cset := by
        by_contra bbad
        simp at bbad
        simp only [cset] at bbad
        have: (cpoly g).roots ≤ Multiset.ofList [-1] := by
          apply Multiset.le_iff_count.mpr
          intro b
          rcases (em (b ∈ (cpoly g).roots)) with isroot | notroot
          · have that:_:= bbad b
            have tt: ¬ (b ≠ 1 ∧ b ≠ -1) := by
              by_contra bbb
              exact that ⟨isroot, bbb⟩
            simp at tt
            rcases (em (b=1)) with f1 | f2
            · rw [f1]
              rw [this]
              norm_num
            --
            rw [tt f2]
            simp only [mcount] at misone
            rw [misone]
            norm_num
          have :_ := Multiset.count_eq_zero_of_notMem notroot
          rw [this]
          norm_num

        have :_:=  Multiset.card_le_card this
        simp at this
        rw [num_roots_eq_3 g] at this
        norm_num at this


      set c := Classical.choose ne
      have cspec := Classical.choose_spec ne
      change c ∈ cset at cspec
      simp only [cset] at cspec
      have :_:= flem2 g cspec.left cspec.right
      have form : (cpoly g).roots = Multiset.ofList [-1, c, CONJ c] := by
        symm
        apply Multiset.eq_of_le_of_card_le
        rotate_left
        · simp
          rw [num_roots_eq_3 g]

        apply Multiset.le_iff_count.mpr
        intro a
        have nodup: [-1, c, CONJ c].Nodup := by
          simp
          constructor
          constructor
          · by_contra isone
            symm at isone
            exact cspec.right.right isone
          --
          · by_contra bad
            have:  -1 = CONJ (-1) := by
              simp [CONJ]
            rw [this] at bad
            apply congrArg CONJ at bad
            simp at bad
            simp [CONJ] at bad
            symm at bad
            exact cspec.right.right bad
          --
          exact this
          --

        rcases (em (a = -1)) with imo | nimo
        · rw [imo]
          have : List.count (-1) [-1, c, CONJ c] = 1  := by
            apply List.count_eq_one_of_mem nodup
            simp
          simp [this]
          simp [mcount] at misone
          rw [misone]
        · rcases (em (a = c)) with imc | nimc
          · rw [imc]
            have : List.count (c) [-1, c, CONJ c] = 1  := by
              apply List.count_eq_one_of_mem nodup
              simp
            simp [this]
            have := Multiset.count_pos.mpr cspec.left
            rw [Polynomial.count_roots] at this
            linarith
          · rcases (em (a = CONJ c)) with imcc | nimcc
            · rw [imcc]
              have : List.count (CONJ c) [-1, c, CONJ c] = 1  := by
                apply List.count_eq_one_of_mem nodup
                simp
              simp
              rw [this]
              have : CONJ c ∈  (cpoly g).roots := by
                apply conj_roots_2 g c
                exact cspec.left
              have := Multiset.count_pos.mpr this
              rw [Polynomial.count_roots] at this
              linarith
            · simp
              have :List.count a [-1, c, CONJ c]=0 := by
                apply List.count_eq_zero.mpr
                simp
                constructor
                · exact nimo
                constructor
                · exact nimc
                · exact nimcc
              rw [this]
              simp

      rw [form]
      simp
      apply conj_mul_roots
      exact cspec.left
    rw [det_as_prod g] at negdet
    norm_num at negdet

  have no_min_one: mcount = 0 := by
    omega

  let cset := {x:ℂ | x ∈ (cpoly g).roots  ∧ x ≠ 1 ∧ x ≠ -1}
  have ne : ∃ z, z ∈ cset := by
        by_contra bbad
        simp at bbad
        simp only [cset] at bbad
        have simpl: ∀ (x : ℂ),  x ∈ (cpoly g).roots → 1 = x := by
          intro x
          intro lhs
          have aa:= bbad x
          have bb: x ≠ -1 := by
            simp only [mcount] at no_min_one
            have that:= Multiset.count_eq_zero.mp no_min_one
            by_contra ism1
            rw [ism1] at lhs
            exact that lhs

          by_contra ne1
          have back: x ≠ 1 := by exact fun a ↦ ne1 (id (Eq.symm a))
          exact aa ⟨lhs, back, bb⟩
        have other:_:= Multiset.count_eq_card.mpr simpl
        rw [num_roots_eq_3] at other
        simp only [count] at neq3
        apply neq3 other

  set c := Classical.choose ne
  have cspec := Classical.choose_spec ne
  change c ∈ cset at cspec
  simp only [cset] at cspec
  have conjtoo:_:= conj_roots_2 g c (cspec.left)
  have conjdiff_c : CONJ c ≠ c := (flem2 g cspec.left cspec.right).symm

  have countnot2: count ≠ 2 := by
    by_contra countistwo
    simp only [count] at countistwo
    have horns:∀ w ∈ (cpoly g).roots, w = 1 ∨ w = -1 := by
      apply tight_space_lemma g
      rw [countistwo]
      simp
    have havemin: -1 ∈ (cpoly g).roots := by
      let cset := {x:ℂ | x ∈ (cpoly g).roots  ∧ x ≠ 1}
      have ne : ∃ z, z ∈ cset := by
        by_contra allone
        simp only [cset] at allone

        have simpl: ∀ (x : ℂ),  x ∈ (cpoly g).roots → 1 = x := by
          intro x
          intro lhs
          symm
          by_contra ne1
          have : ∃ z, z ∈ {x | x ∈ (cpoly g).roots ∧ x ≠ 1} := by
            use x
            exact ⟨lhs, ne1⟩
          exact allone this

        have other:_:= Multiset.count_eq_card.mpr simpl
        rw [num_roots_eq_3] at other
        simp only [count] at neq3
        apply neq3 other

      set c := Classical.choose ne
      have cspec := Classical.choose_spec ne
      change c ∈ cset at cspec
      simp only [cset] at cspec
      have :_:=horns c cspec.left
      rcases  this with e1 | e2
      · exfalso
        rw [e1] at cspec
        simp at cspec
      rw [e2] at cspec
      exact cspec.left
    simp only [mcount] at no_min_one

    have bbad:_:= Multiset.count_ne_zero.mpr havemin
    rw [no_min_one] at bbad
    norm_num at bbad

  have countnot0: count ≠ 0 := by
    by_contra countiszero
    let cset2 := {x:ℂ | x ∈ (cpoly g).roots  ∧ x ≠ 1  ∧ x ≠ -1 ∧ x ≠ c ∧ x ≠ CONJ c}
    have ne2 : ∃ z, z ∈ cset2 := by
      by_contra bbbad
      simp at bbbad
      simp only [cset2] at bbbad
      have : (cpoly g).roots ≤ Multiset.ofList [c, CONJ c] := by
        apply Multiset.le_iff_count.mpr
        intro a
        rcases (em (a = 1)) with a1 | a2
        --
        · rw [a1]
          simp only [count] at countiszero
          rw [countiszero]
          simp
        --
        rcases (em (a = -1)) with ma1 | ma2
        · rw [ma1]
          simp only [mcount] at no_min_one
          rw [no_min_one]
          simp
        --
        have cmult:((cpoly g).roots.count c = 1) := by
          apply conj_roots_4
          · exact cspec.left
          exact cspec.right
        rcases (em (a = c)) with ca1 | ca2
        · rw [ca1]
          rw [cmult]
          simp
        --
        rcases (em (a = CONJ c)) with cca1 | cca2
        · rw [cca1]
          have cmultc:((cpoly g).roots.count (CONJ c) = 1) := by
            rw [←conj_roots_3]
            exact cmult
          rw [cmultc]
          simp
        --
        have : Multiset.count a (cpoly g).roots = 0 := by
          apply Multiset.count_eq_zero.mpr
          by_contra isroot
          exact bbbad a ⟨isroot, a2, ma2, ca2, cca2⟩
        rw [this]
        simp

      have := Multiset.card_le_card this
      rw [num_roots_eq_3] at this
      simp at this



    set c2 := Classical.choose ne2
    have cspec2 := Classical.choose_spec ne2
    change c2 ∈ cset2 at cspec2
    simp only [cset2] at cspec2
    have conjtoo2:_:= conj_roots_2 g c2 (cspec2.left)
    let big:= Multiset.ofList [c, CONJ c, c2, CONJ c2]
    have nodup: [c, CONJ c, c2, CONJ c2].Nodup := by
      simp
      constructor
      constructor
      · by_contra eq
        symm at eq
        exact conjdiff_c eq
      --
      constructor
      · by_contra eqcs
        symm at eqcs
        exact cspec2.right.right.right.left eqcs
      --
      · by_contra eqcs
        apply congrArg CONJ at eqcs
        simp [CONJ] at eqcs
        change CONJ c = c2 at eqcs
        symm at eqcs
        exact cspec2.right.right.right.right eqcs
      --
      constructor
      constructor
      --
      · by_contra bbb
        symm at bbb
        exact cspec2.right.right.right.right bbb
      ---
      · by_contra bbb
        simp [CONJ] at bbb
        have so: c = c2 := by
          apply star_inj.mp
          exact bbb

        symm at so
        exact cspec2.right.right.right.left so
      · apply flem2 g
        · exact cspec2.left
        constructor
        · exact cspec2.right.left
        exact cspec2.right.right.left



    have bigsub : big ≤ (cpoly g).roots := by
      simp [big]
      apply Multiset.le_iff_count.mpr
      intro w
      rw [Multiset.coe_count]
      rcases (em (w = c ∨ w = c2 ∨ w = CONJ c ∨ w = CONJ c2) ) with r1 | r2
      · rcases r1 with r11 | r12 | r13 | r14
        · rw [r11]
          have :List.count c ↑[c, CONJ c, c2, CONJ c2] = 1 := by
            apply List.count_eq_one_of_mem
            · exact nodup
            simp
          rw [this]
          apply Multiset.one_le_count_iff_mem.mpr
          exact cspec.left
        · rw [r12]
          have :List.count c2 ↑[c, CONJ c, c2, CONJ c2] = 1 := by
            apply List.count_eq_one_of_mem
            · exact nodup
            simp
          rw [this]
          apply Multiset.one_le_count_iff_mem.mpr
          exact cspec2.left
        · rw [r13]
          have :List.count (CONJ c) ↑[c, CONJ c, c2, CONJ c2] = 1 := by
            apply List.count_eq_one_of_mem
            · exact nodup
            simp
          rw [this]
          apply Multiset.one_le_count_iff_mem.mpr
          exact conjtoo
        · rw [r14]
          have :List.count (CONJ c2) ↑[c, CONJ c, c2, CONJ c2] = 1 := by
            apply List.count_eq_one_of_mem
            · exact nodup
            simp
          rw [this]
          apply Multiset.one_le_count_iff_mem.mpr
          exact conjtoo2
      · have : List.count w [c, CONJ c, c2, CONJ c2] = 0 := by
          apply List.count_eq_zero.mpr
          simp
          tauto
        rw [this]
        simp

    have card_bound: big.card ≤ (cpoly g).roots.card  := by
      apply Multiset.card_le_card
      simp [bigsub]
    have : 4 ≤ (cpoly g).roots.card  := by
      simp [big] at card_bound
      exact card_bound
    linarith [this, (num_roots_eq_3 g)]


  omega


---------


lemma K_id (g : SO3) : K g = ((g_end g).eigenspace 1) := by
  ext w
  simp [K, Module.End.eigenspace]
  simp [kermap, g_end]
  simp [to_R3_linear, ofLp_linear]
  constructor
  · intro lhs
    simp [kermap_raw] at lhs
    simp [g_end_raw]
    rw [sub_eq_iff_eq_add] at lhs
    simp at lhs
    rw [lhs]
  · intro lhs
    simp [kermap_raw]
    rw [sub_eq_iff_eq_add]
    simp
    simp [g_end_raw] at lhs
    apply congrArg WithLp.ofLp at lhs
    simp at lhs
    exact lhs



lemma dim_ker (g : SO3) : g ≠ 1 → Module.finrank ℝ (K g) ≤ 1 := by
  intro gnotone
  have bnd: Module.finrank ℝ (K g)  ≤ (g_end g).charpoly.rootMultiplicity 1 := by
    rw [K_id]
    exact LinearMap.finrank_eigenspace_le (g_end g) 1
  have :_:= spec_lem g gnotone
  simp at this
  rw [←same_char g] at this
  rw [←same_mult g] at this
  rw [this] at bnd
  exact bnd

-- The main result.
set_option maxHeartbeats 1000000 in
-- Lemma is slow
lemma fixed_lemma (g : SO3) : g≠1 →
  ({x ∈ S2 | g • x = x} = ∅ ∨ Nat.card ({x ∈ S2 | g • x = x}) = 2) := by
  intro notone
  have bnd: _:= dim_ker g notone
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp bnd) with dim0 | dim1
  · left
    have zerocons:_:= Module.finrank_eq_zero_iff.mp dim0
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x
    by_contra xins
    have xinsr := xins.right
    have inK: x ∈ K g := by
      simp [K]
      simp [kermap]
      simp [to_R3_linear, ofLp_linear]
      simp [kermap_raw]
      rw [sub_eq_iff_eq_add]
      simp
      rw [SO3_smul_def g x] at xinsr
      have : (to_R3 ((g.val).mulVec x.ofLp)).ofLp = x.ofLp := by
        apply congrArg WithLp.ofLp at xinsr
        exact xinsr
      simp [to_R3] at this
      exact this

    set X: K g:= ⟨x, inK⟩ with Xdef
    have apped: _:=zerocons X
    obtain ⟨a, pa⟩ := apped
    have isz :_:= (smul_eq_zero_iff_right pa.left).mp pa.right
    apply congrArg (fun x ↦ x.val) at isz
    rw [Xdef] at isz
    simp at isz
    rw [isz] at xins
    simp [S2] at xins

  --

  right
  apply Nat.card_eq_two_iff.mpr


  let cset := {x | x ∈ K g  ∧ x ≠ 0}
  have ne  : ∃ z, z ∈ cset  := by
    haveI : NoZeroSMulDivisors ℝ (K g) := inferInstance
    have pos : 0 < Module.finrank ℝ (K g) := by
      rw [dim1]
      norm_num
    have : ∃x : K g, x ≠ 0 := by
      apply (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := K g)).mp
      exact pos
    obtain ⟨x, hx⟩ := this
    use x.val
    simp [cset]
    exact hx


  let nz : K g :=
    let c := Classical.choose ne
    have cspec := Classical.choose_spec ne
    ⟨c, cspec.left⟩


  have is_nz : nz  ≠ 0 := by
    simp [nz]
    exact (Classical.choose_spec ne).right

  have isspan :
    (Submodule.span ℝ {nz} = (⊤: Submodule ℝ (K g))) := by
    exact (finrank_eq_one_iff_of_nonzero nz is_nz).mp (dim1)

  let el: R3 := nz.val
  let el_neg: R3 := -el
  have el_nz : el ≠ 0 := by
    simp [el]
    exact is_nz
  have el_neg_nz : el_neg ≠ 0 := by
    simp [el_neg]
    exact el_nz
  let el_normed := normed el
  let el_normed_neg := normed el_neg
  have rev_el: el = ‖el‖ • el_normed  := by
    simp [el_normed]
    simp [normed]
    simp [smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr el_nz)]
    simp


  have rev_el_neg: el_neg = ‖el_neg‖ • el_normed_neg := by
    simp [el_normed_neg]
    simp [el_neg]
    simp [normed]
    simp [smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr el_nz)]
    simp

  have prop: (g.val).mulVec el.ofLp - el.ofLp = 0 := by
    have prop :_:=  nz.property
    simp only [K] at prop
    simp only [kermap] at prop
    rw [LinearMap.mem_ker] at prop
    rw [LinearMap.comp_apply] at prop
    rw [LinearMap.comp_apply] at prop
    simp [ofLp_linear] at prop
    change to_R3_linear ((kermap_raw g) (el).ofLp) = 0 at prop
    simp [to_R3_linear] at prop
    simp [kermap_raw] at prop
    exact prop


  have el_normed_in_s2 : el_normed ∈ S2 := normed_in_S2 el_nz
  have el_normed_neg_in_s2 : el_normed_neg ∈ S2 := normed_in_S2 el_neg_nz
  have el_normed_fixed : g • el_normed = el_normed := by
    simp [el_normed]
    simp [normed]
    rw [smul_comm]
    apply congrArg
    rw [sub_eq_iff_eq_add] at prop
    simp at prop
    rw [SO3_smul_def g el]
    rw [prop]
    rfl

  have el_normed_neg_fixed : g • el_normed_neg = el_normed_neg := by
    simp [el_normed_neg, el_neg]
    simp [normed]
    rw [smul_comm]
    apply congrArg
    rw [sub_eq_iff_eq_add] at prop
    simp at prop
    rw [SO3_smul_def g el]
    rw [prop]
    rfl

  have cconj:  el_normed ∈ S2 ∧ g • el_normed = el_normed := ⟨el_normed_in_s2, el_normed_fixed⟩
  have cconj_neg:  el_normed_neg ∈ S2 ∧ g • el_normed_neg = el_normed_neg :=
    ⟨el_normed_neg_in_s2, el_normed_neg_fixed⟩
  let F: {x | x ∈ S2 ∧ g • x = x} := ⟨el_normed, cconj⟩
  let Fneg: {x | x ∈ S2 ∧ g • x = x} := ⟨el_normed_neg, cconj_neg⟩
  use F, Fneg
  constructor
  · simp [F, Fneg, el_normed, el_normed_neg, el_neg, normed]
    by_contra bad
    apply congrArg (fun x ↦ x + (‖el‖⁻¹ • el)) at bad
    simp at bad
    have  two: (2: ℝ) • ‖el‖⁻¹ • el  = 0 := by
      rw [two_smul]
      exact bad
    simp at two
    exact el_nz two
  · apply Set.eq_univ_iff_forall.mpr

    intro v
    have vprop: _:= v.prop
    simp only [S2, Metric.sphere]  at vprop
    let k:= v.val
    have inker: k ∈ K g := by
      simp [K]
      simp [kermap]
      simp [ofLp_linear]
      simp [to_R3_linear]
      simp [kermap_raw]
      have vpr := vprop.right
      rw [SO3_smul_def g  v ] at vpr
      simp [to_R3] at vpr
      apply congrArg WithLp.ofLp at vpr
      simp at vpr
      rw [vpr]
      dsimp [k]
      simp



    have ininsp: ⟨k, inker⟩ ∈  Submodule.span ℝ {nz} := by
      rw [isspan]
      simp

    have :_:= Submodule.mem_span_singleton.mp ininsp
    obtain ⟨a, pa⟩ := this
    have cast: a • el = k := by
      apply congrArg (fun x ↦ x.val) at pa
      simp at pa
      exact pa
    rw [rev_el] at cast
    have cast_old := cast
    apply congrArg (fun w ↦ ‖w‖) at cast
    rw [norm_smul] at cast
    rw [norm_smul] at cast
    have normk: ‖k‖ = 1 := by
      dsimp [k]
      have :_:=vprop.left
      rw [←this]
      simp


    rw [normk] at cast
    have nn: ‖‖el‖‖  = ‖el‖:=by
      norm_num
    rw [nn] at cast
    have obv:  ‖el_normed‖ = 1 := by
      simp [el_normed]
      simp [normed]
      simp [norm_smul]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr el_nz)

    rw [obv] at cast
    simp at cast
    have cs: a = ‖el‖⁻¹ ∨ a = -‖el‖⁻¹ := by
      rcases abs_cases a with pos0 | neg0
      · rw [pos0.left] at cast
        left
        apply eq_inv_of_mul_eq_one_left
        exact cast
      · right
        rw [neg0.left] at cast
        rw [←neg_mul_eq_neg_mul] at cast
        rw [neg_eq_iff_eq_neg] at cast
        apply congrArg (fun x ↦ x * ‖el‖⁻¹) at cast
        simp at cast
        rw [mul_assoc] at cast
        rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr el_nz)] at cast
        simp at cast
        exact cast

    rcases cs with pos | neg
    · rw [pos] at cast_old
      rw [smul_smul] at cast_old
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr el_nz)] at cast_old
      simp at cast_old
      have : v = F := by
        simp [F]
        simp [cast_old]
        rfl
      rw [this]
      simp
    · rw [neg] at cast_old
      rw [smul_smul] at cast_old
      rw [neg_mul] at cast_old
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr el_nz)] at cast_old
      simp at cast_old
      rw [neg_eq_iff_eq_neg] at cast_old
      have:  el_normed_neg = k := by
        simp [el_normed_neg]
        simp [el_normed] at cast_old
        simp [el_neg]
        simp [normed]
        simp [normed] at cast_old
        rw [cast_old]
        simp
      have : v = Fneg := by
        simp [Fneg]
        simp [this]
        rfl
      rw [this]
      simp
end TilleyBT

-- Adapted from BanachTarski/Rot.lean.
namespace TilleyBT
/-- Here we define and develop basic properties of the parametrized family `rot`
of rotations.  We work with both this family and the corresponding family
`rot_iso` of isometries.

It is much easier to work with the isometry representation as much as possible
and convert back to matrices at the end (in particular, see lemma `same_action`). -/

--  Section Goal:
-- Define two submodules of R3 corresponding the the axis of rotation
-- and the space orthogonal to the axis.

instance R3_dim_3 : Fact (Module.finrank ℝ R3 = 2 + 1) := by
  simp
  trivial

lemma s2_nonzero (ax : S2) : ax ≠ (0:R3) := by
  have ax_prop := ax.property
  simp only [S2] at ax_prop
  simp only [Metric.sphere] at ax_prop
  by_contra isz
  rw [isz] at ax_prop
  simp at ax_prop

noncomputable def ax_space (ax : S2) : Submodule ℝ R3 := (ℝ ∙ ax.val)
noncomputable def orth (ax : S2) : Submodule ℝ R3 := (ℝ ∙ ax.val)ᗮ
instance orth_dim_2 (ax : S2) : Fact (Module.finrank ℝ (orth ax) = 2) := by
  apply fact_iff.mpr
  simp [orth]
  apply Submodule.finrank_orthogonal_span_singleton
  exact s2_nonzero ax

def choice_set (ax : S2) : Set (orth ax) := {x : (orth ax) | x ≠ 0}

lemma orth_nonempty (ax : S2) : ∃ y, y∈ (choice_set ax) := by
  by_contra bad
  simp at bad
  simp [choice_set] at bad
  have isbot_orth: (orth ax) = ⊥ := by exact (Submodule.eq_bot_iff (orth ax)).mpr bad
  have istop_ax : (ax_space ax) = ⊤ := by
    exact Submodule.orthogonal_eq_bot_iff.mp isbot_orth
  simp [ax_space] at istop_ax
  apply congrArg (fun S: (Submodule ℝ R3) ↦ Module.finrank ℝ S) at istop_ax
  simp at istop_ax
  set gen : Set R3 := {ax.val}
  have : (Module.finrank ℝ  (Submodule.span ℝ gen)) ≤ gen.toFinset.card  := finrank_span_le_card gen
  rw [istop_ax] at this
  simp [gen] at this


noncomputable def x_B_c (ax : S2) : choice_set ax :=
  ⟨Classical.choose (orth_nonempty ax), Classical.choose_spec (orth_nonempty ax)⟩

noncomputable def x_B (ax : S2) : (orth ax) :=
  let nr:= 1/ ‖(x_B_c ax).val‖
  nr • ((x_B_c ax).val)

lemma x_B_nz (ax : S2) : (x_B ax) ≠ 0 := by
  let nr:= 1/ ‖(x_B_c ax).val‖
  change nr • (x_B_c ax).val ≠ 0
  let prop := (x_B_c ax).property
  simp only [choice_set] at prop
  by_contra bad
  simp at bad
  rcases bad with c1 | c2
  · simp [nr] at c1
    rw [c1] at prop
    simp at prop
  · rw [c2] at prop
    simp at prop


-- Not sure if this is optimal, to get our rightAnglerotation basis below, we need
-- an orientation, and to get an orientation we seem to need a basis.
noncomputable def tmp_basis (ax : S2) : OrthonormalBasis (Fin 2) ℝ (orth ax) :=
  OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by exact s2_nonzero ax)

noncomputable def plane_o (ax : S2) : Orientation ℝ (orth ax) (Fin 2) :=
  (tmp_basis ax).toBasis.orientation

noncomputable def orth_B (ax : S2) : Module.Basis (Fin 2) ℝ (orth ax) :=
  (plane_o ax).basisRightAngleRotation (x_B ax) (x_B_nz ax)

noncomputable def ax_B (ax : S2) : Module.Basis (Fin 1) ℝ (ax_space ax) :=
  have ismem: ax.val ∈ ax_space ax := by
    apply Submodule.mem_span_of_mem
    simp
  let gen: ax_space ax := ⟨ax, ismem⟩
  let v: Fin 1 → (ax_space ax) := ![gen]
  let hon: LinearIndependent ℝ v := by
    simp
    have :_:= ax.property
    simp only [S2] at this
    simp only [Metric.sphere] at this
    simp [v]
    simp [gen]
    by_contra bad
    rw [bad] at this
    simp at this

  let hsp: ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    simp [v]
    simp [gen]
    apply (Submodule.span_singleton_eq_top_iff ℝ _).mpr
    rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c, Subtype.ext hc⟩

  Module.Basis.mk hon hsp



-- Section goal:
-- Define rot_iso: the isometries that we will show to
-- correspond to our members of SO(3)

noncomputable def rot_iso_plane_equiv (ax : S2) (θ : ℝ) : (orth ax) ≃ₗᵢ[ℝ] (orth ax) :=
  (plane_o ax).rotation θ
noncomputable def rot_iso_plane_to_st (ax : S2) (θ : ℝ) : (orth ax) →ₗᵢ[ℝ] (orth ax)  :=
  (rot_iso_plane_equiv ax θ).toLinearIsometry

lemma triv_rot_inner (ax : S2) : (rot_iso_plane_to_st ax 0) = 1 := by
  simp [rot_iso_plane_to_st]
  simp [rot_iso_plane_equiv]
  apply LinearIsometry.ext
  intro x
  simp

noncomputable def operp (ax : S2) (v : R3):= (orth ax).orthogonalProjection v
noncomputable def spar (ax : S2) (v : R3) := (ℝ ∙ ax.val).starProjection v

lemma operp_add (ax : S2) : operp ax (u + v) = (operp ax u) + (operp ax v) := by
  simp [operp]

lemma spar_add (ax : S2) : spar ax (u + v) = (spar ax u) + (spar ax v) := by
  simp [spar]


lemma operp_spar (ax : S2) : operp ax (spar ax v) = 0 := by
  simp [operp, spar]
  simp [orth]

lemma spar_spar (ax : S2) : (spar ax (spar ax v)) = spar ax v := by
  simp [spar]
  set V := (Submodule.span ℝ {ax.val}).starProjection v with vdef
  have : (Submodule.span ℝ {ax.val}).starProjection V = V :=by
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [vdef]
    simp
  exact this

lemma spar_operp (ax : S2) : (spar ax (operp ax v)) = 0 := by
  simp [operp]
  simp [orth]
  simp [spar]
  set V := (Submodule.span ℝ {ax.val}).starProjection v with vdef
  have : (Submodule.span ℝ {ax.val}).starProjection V = V :=by
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [vdef]
    simp
  simp [this]


lemma spar_of_orth (ax : S2) (x : R3) : x ∈ orth ax → spar ax x = 0 := by
  intro lhs
  simp [orth] at lhs
  simp [spar]
  apply (Submodule.starProjection_apply_eq_zero_iff (Submodule.span ℝ {ax.val})).mpr
  exact lhs

lemma spar_of_ax_space (ax : S2) (x : R3) : x ∈ ax_space ax → spar ax x = x := by
  simp [ax_space, spar]
  intro lhs
  have := Submodule.mem_span_singleton.mp lhs
  obtain ⟨a, pa⟩ := this
  rw [←pa]
  simp
  apply congrArg
  apply Submodule.starProjection_eq_self_iff.mpr
  simp

lemma operp_of_ax_space (ax : S2) (x : R3) : x ∈ ax_space ax → operp ax x = 0 := by
  simp [ax_space, operp]
  intro lhs
  simp [orth]
  exact lhs

lemma rips_add (ax : S2) (v : orth ax) :
  (rot_iso_plane_to_st ax S (rot_iso_plane_to_st ax T v)) =
  (rot_iso_plane_to_st ax (S + T) v) := by
  simp [rot_iso_plane_to_st, rot_iso_plane_equiv]


noncomputable def up (ax : S2) := (Submodule.subtypeₗᵢ (orth ax))
lemma up_mem (ax : S2) (v : orth ax) : (up ax v) ∈ orth ax := by
  simp [up]


lemma operp_up (ax : S2) (v : orth ax) : operp ax ((up ax) v)  = v := by
  simp [up, operp]

lemma operp_up_2 (ax : S2) (v : orth ax) : operp ax (↑v)  = v := by
  simp [operp]

lemma spar_up_2 (ax : S2) (v : orth ax) : spar ax (↑v) = 0 := by
  have : ↑v ∈ orth ax := by simp
  exact spar_of_orth ax v this

lemma spar_up_rot (ax : S2) (v : orth ax) : spar ax ((up ax) v) = 0 := by
  simp only [up]
  have vinorth : (((orth ax).subtypeₗᵢ) v) ∈ (orth ax) := by
    simp
  have := spar_of_orth ax ((orth ax).subtypeₗᵢ v) vinorth
  exact this

lemma el_by_parts (ax : S2) (x : R3) : x = ↑((operp ax x)) + spar ax x := by
  change x = (ℝ ∙ ax.val)ᗮ.starProjection x + (ℝ ∙ ax.val).starProjection x
  rw [add_comm, Submodule.starProjection_add_starProjection_orthogonal]

noncomputable def ang_diff (axis : S2) (s t : R3) : Real.Angle :=
  (plane_o axis).oangle (operp axis s) (operp axis t)

noncomputable def rot_by_parts (ax : S2) (θ : ℝ) := fun v ↦ (
    (((up ax).comp (rot_iso_plane_to_st ax θ)) (operp ax v)) + (spar ax v)
  )

lemma triv_rot_by_parts (ax : S2) : (rot_by_parts ax 0) = (id: R3 →R3) := by
  funext w
  simp [rot_by_parts]
  rw [triv_rot_inner]
  simp
  exact (el_by_parts ax w).symm


lemma rot_by_parts_comp (ax : S2) (θ τ : ℝ) :
  rot_by_parts ax θ (rot_by_parts ax τ x) = rot_by_parts ax (θ + τ) x := by
    simp [rot_by_parts]
    simp [operp_add]
    simp [spar_add]
    simp [operp_up]
    simp [operp_spar]
    simp [spar_up_rot]
    simp [spar_spar]
    rw [rips_add]


noncomputable def rot_iso (ax : S2) (θ : ℝ) : R3 ≃ₗᵢ[ℝ] R3  := {
  toFun := rot_by_parts ax θ
  invFun := rot_by_parts ax (-θ)
  left_inv := by
    simp [Function.LeftInverse]
    intro x
    rw [rot_by_parts_comp]
    simp
    rw [triv_rot_by_parts]
    simp

  right_inv := by
    simp [Function.RightInverse]
    intro x
    rw [rot_by_parts_comp]
    simp
    rw [triv_rot_by_parts]
    simp

  map_add' := by
    intro x y
    simp [rot_by_parts, operp, spar]
    grind

  map_smul' := by
    intro m x
    simp [rot_by_parts, operp, spar]

  norm_map' := by
    intro x
    simp
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [Submodule.norm_sq_eq_add_norm_sq_projection  (rot_by_parts ax θ x) (orth ax)]
    rw [Submodule.norm_sq_eq_add_norm_sq_projection  x (orth ax)]
    have zero_lem1: (orth ax).starProjection (spar ax x) = 0 := by
      simp [orth, spar]
      have idem : (Submodule.span ℝ {ax.val}).starProjection
          ((Submodule.span ℝ {ax.val}).starProjection x) =
        ((Submodule.span ℝ {ax.val}).starProjection) x := by
          apply Submodule.starProjection_eq_self_iff.mpr
          simp
      rw [idem]
      simp
    congr 1
    · apply congrArg (fun x ↦ x^2)
      simp [rot_by_parts]
      rw [zero_lem1]
      simp [operp]
      simp [up]
      simp [Submodule.norm_coe]
    --
    apply congrArg (fun x ↦ x^2)
    simp [rot_by_parts]
    rw [zero_lem1]
    simp
    simp [spar]
    congr 1
    simp [up]
    simp [orth]

}

lemma rot_iso_comp (ax : S2) (θ τ : ℝ) :
  rot_iso ax θ (rot_iso ax τ x) = rot_iso ax (θ + τ) x := by
  simp [rot_iso]
  simp [rot_by_parts_comp]


lemma rot_iso_fixed_back (axis : S2) (v : R3) (k : ℤ) : (rot_iso axis (2 * Real.pi * k)) v = v := by
  simp [rot_iso]
  simp [rot_by_parts]
  simp [rot_iso_plane_to_st, rot_iso_plane_equiv]

  have angcoe: Real.Angle.coe (2 * Real.pi * ↑k) = (0:ℝ) := by
    apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr
    simp
  rw [angcoe]
  simp
  exact (el_by_parts axis v).symm


lemma triv_rot_iso (ax : S2) : rot_iso ax 0 = 1 := by
  have isidsym: (rot_iso ax 0) = (fun x: R3 ↦ x) := by
    funext w
    simp [rot_iso]
    simp [rot_by_parts]
    rw [triv_rot_inner]
    simp [up]
    exact (el_by_parts ax w).symm
  apply LinearIsometryEquiv.ext
  intro x
  rw [isidsym]
  simp


instance orth_dim_3 : Fact (Module.finrank ℝ R3 = 3) := by
  simp
  trivial

noncomputable def Basis3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

----------------

-- Section Goal:

-- Define the family `rot` of matrices in SO(3), and
-- show the correspondence between `rot` and `rot_iso`.
-- Crucually we prove
-- lemma same_action (ax : S2) (s : R3) : rot ax T • s = (rot_iso ax T) s

abbrev mod_dim : (Fin 2) → Type
  | ⟨0,_⟩ => Fin 2
  | ⟨1,_⟩ => Fin 1

instance mod_dim_fintype (i : Fin 2) : Fintype (mod_dim i) :=
  match i with
  | ⟨0, _⟩ => Fin.fintype 2
  | ⟨1, _⟩ => Fin.fintype 1

instance mod_dim_decidableEq (i : Fin 2) : DecidableEq (mod_dim i) :=
  match i with
  | ⟨0, _⟩ => by
    simp [mod_dim]
    exact instDecidableEqFin 2
  | ⟨1, _⟩ => by
    simp [mod_dim]
    exact instDecidableEqFin 1

noncomputable def submods (ax : S2) : Fin 2 → Submodule ℝ R3 := ![orth ax, ax_space ax]

lemma internal_pr (ax : S2) : DirectSum.IsInternal (submods ax):= by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  --
  · have inter: (ax_space ax) ⊓ (orth ax)  = ⊥ := by
      simp [orth]
      simp [ax_space]
      exact (ax_space ax).inf_orthogonal_eq_bot

    simp [iSupIndep]
    constructor

    · simp [Disjoint]
      intro x
      simp [submods]
      intro lhs lhs2
      apply le_iSup_iff.mp at lhs2
      have th := lhs2 (ax_space ax)
      simp at th
      have bad : x ≤ ⊥ := by
        rw [←inter]
        simp
        constructor
        · exact th
        · exact lhs
      simpa using bad
    · simp [Disjoint]
      intro x
      simp [submods]
      intro lhs lhs2
      apply le_iSup_iff.mp at lhs2
      have th := lhs2 (orth ax)
      simp at th
      have bad : x ≤ ⊥ := by
        rw [←inter]
        simp
        constructor
        · exact lhs
        · exact th
      simpa using bad

  · simp [iSup]
    simp [submods]
    simp [ax_space, orth]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection



noncomputable def sm_bases (ax : S2) : (i : Fin 2) → (Module.Basis (mod_dim i) ℝ (submods ax i))
| ⟨0, _⟩ => (orth_B ax)
| ⟨1, _⟩ => (ax_B ax)


lemma hf (ax : S2) : ∀ i, Set.MapsTo (rot_iso ax θ).toLinearMap (submods ax i) (submods ax i) := by
  intro i
  fin_cases i
  · simp
    simp [submods]
    simp [rot_iso]
    simp [Set.MapsTo]
    simp [rot_by_parts]
    intro x lhs
    rw [spar_of_orth ax x lhs]
    simp
    exact up_mem ax ((rot_iso_plane_to_st ax θ) (operp ax x))
  --
  simp [Set.MapsTo]
  intro x lhs
  simp [submods]
  simp [submods] at lhs
  simp [rot_iso]
  simp [rot_by_parts]
  rw [operp_of_ax_space ax x lhs]
  simp
  have :_:= spar_of_ax_space ax x lhs
  rw [this]
  exact lhs

def PROD_BLOCK := Matrix ((i : Fin 2) × mod_dim i) ((i : Fin 2) × mod_dim i) ℝ


noncomputable def rot_mat_block_1 (ax : S2) (θ : ℝ) : PROD_BLOCK :=
 (LinearMap.toMatrix
  ((internal_pr ax).collectedBasis (sm_bases ax))
  ((internal_pr ax).collectedBasis (sm_bases ax)))
  (rot_iso ax θ).toLinearEquiv



noncomputable def rot_mat_block_2 (ax : S2) (θ : ℝ) : PROD_BLOCK:=
  Matrix.blockDiagonal'
  fun i ↦ LinearMap.toMatrix (sm_bases ax i) (sm_bases ax i) ((rot_iso ax θ).restrict (hf ax i))


lemma rot_mat_block_prop (ax : S2) (θ : ℝ) : rot_mat_block_1 ax θ = rot_mat_block_2 ax θ := by
  simp [rot_mat_block_1, rot_mat_block_2]
  exact LinearMap.toMatrix_directSum_collectedBasis_eq_blockDiagonal'
    (internal_pr ax) (internal_pr ax) (sm_bases ax) (sm_bases ax) (hf ax)



lemma block_1_lem (ax : S2) :
  LinearMap.toMatrix (sm_bases ax 0) (sm_bases ax 0) ((rot_iso ax θ).restrict (hf ax 0)) =
  !![θ.cos, -θ.sin; θ.sin, θ.cos]  := by

  have restr_lem: (rot_iso ax θ).restrict (hf ax 0) =
    (rot_iso_plane_to_st ax θ).toLinearMap := by

    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ↥(orth ax) at x
    change rot_by_parts ax θ x = ↑(rot_iso_plane_to_st ax θ x)
    simp [rot_by_parts, up, operp_up_2, spar_up_2]

  rw [restr_lem]
  simp [sm_bases]
  simp [rot_iso_plane_to_st]
  simp [rot_iso_plane_equiv]

  let x: (orth ax) := x_B ax
  have hx: x≠ 0 := x_B_nz ax

  have inter:  ((plane_o ax).rotation θ).toLinearIsometry.toLinearMap =
    Matrix.toLin
      ((plane_o ax).basisRightAngleRotation x hx)
      ((plane_o ax).basisRightAngleRotation x hx)
      !![θ.cos, -θ.sin; θ.sin, θ.cos] := (plane_o ax).rotation_eq_matrix_toLin θ hx

  have sameorth: (orth_B ax) = ((plane_o ax).basisRightAngleRotation x hx ) := by
    simp [orth_B]
    simp [x]

  rw [sameorth]
  rw [inter]
  set B:= ((plane_o ax).basisRightAngleRotation x hx) with Bdef
  set R:= !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
  exact LinearMap.toMatrix_toLin B B R

lemma block_2_lem (ax : S2) :
  LinearMap.toMatrix (sm_bases ax 1) (sm_bases ax 1) ((rot_iso ax θ).restrict (hf ax 1)) =
    !![1;] := by

  have restr_lem: (rot_iso ax θ).restrict (hf ax 1) = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change rot_by_parts ax θ x = ↑x
    simp [rot_by_parts, up, spar_of_ax_space ax x x.property, operp_of_ax_space ax x x.property]

  rw [restr_lem]
  change LinearMap.toMatrix (ax_B ax) (ax_B ax) LinearMap.id = _
  simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma block_repr (ax : S2) (θ : ℝ) :
   (LinearMap.toMatrix
  ((internal_pr ax).collectedBasis (sm_bases ax))
  ((internal_pr ax).collectedBasis (sm_bases ax)))
  (rot_iso ax θ).toLinearMap
  =
  Matrix.blockDiagonal' (fun i ↦
  match i with
  | ⟨0, _⟩ =>  !![θ.cos, -θ.sin; θ.sin, θ.cos]
  | ⟨1, _⟩ =>  !![1;]
  ) := by
  have :_:=rot_mat_block_prop (ax : S2) (θ : ℝ)
  simp [rot_mat_block_1] at this
  simp [rot_mat_block_2] at this
  have eq_funs: (fun i ↦ (LinearMap.toMatrix (sm_bases ax i) (sm_bases ax i))
      (((rot_iso ax θ).toLinearEquiv).restrict (hf ax i))) =
    (fun i ↦ match i with
      | ⟨0, _⟩ => (LinearMap.toMatrix (sm_bases ax 0) (sm_bases ax 0))
          (((rot_iso ax θ).toLinearEquiv).restrict (hf ax 0))
      | ⟨1, _⟩ => (LinearMap.toMatrix (sm_bases ax 1) (sm_bases ax 1))
          (((rot_iso ax θ).toLinearEquiv).restrict (hf ax 1))
    ) := by
    funext w
    fin_cases w
    · simp
    · simp

  rw [eq_funs] at this

  rw [block_1_lem] at this
  rw [block_2_lem] at this

  exact this

noncomputable def rot_mat_inner (θ : ℝ) : MAT :=
    !![
      θ.cos, -θ.sin, 0;
      θ.sin, θ.cos, 0;
      0, 0, 1;
    ]

noncomputable def rot_mat_inner_trans (θ : ℝ) : MAT :=
    !![
      θ.cos, θ.sin, 0;
      -θ.sin, θ.cos, 0;
      0, 0, 1;
    ]

lemma rmi_trans_equiv (θ : ℝ) :
(rot_mat_inner θ).transpose = (rot_mat_inner_trans θ) := by
  simp [rot_mat_inner, rot_mat_inner_trans]
  ext i j
  fin_cases i, j
  <;> simp



lemma rot_mat_inner_is_special (θ : ℝ) : rot_mat_inner θ ∈ SO3 := by
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    rw [rmi_trans_equiv]
    simp only [rot_mat_inner, rot_mat_inner_trans]
    rw [Matrix.mul_fin_three]
    simp
    repeat rw [←sq]
    rw [Real.sin_sq_add_cos_sq θ]
    rw [add_comm (Real.cos θ ^ 2)]
    rw [Real.sin_sq_add_cos_sq θ]
    rw [mul_comm]
    simp
    rw [Matrix.one_fin_three]
  · simp [rot_mat_inner]
    rw [Matrix.det_fin_three]
    simp
    repeat rw [←sq]
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq θ

def fTS_fun : Fin 3 →  ((i : Fin 2) × mod_dim i) :=
    (fun k => match k with
      | ⟨0, _⟩ => ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
      | ⟨1, _⟩ => ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
      | ⟨2, _⟩ => ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩
    )

lemma fTS_fun_bij : Function.Bijective fTS_fun := by
  simp [Function.Bijective]
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> revert h <;> decide
  · simp [Function.Surjective]
    intro b
    fin_cases b
    · simp
      use 0
      rfl
    · simp
      use 1
      rfl
    · simp
      use 2
      rfl


-- Define an equivalence between Fin 3 and the sigma type
noncomputable def finToSigma : Fin 3 ≃ ((i : Fin 2) × mod_dim i) :=
  Equiv.ofBijective fTS_fun fTS_fun_bij

-- Reindex the collected basis
noncomputable def COB_MB (ax : S2) : Module.Basis (Fin 3) ℝ R3 :=
  ((internal_pr ax).collectedBasis (sm_bases ax)).reindex finToSigma.symm

lemma COB_MB_is_ortho (ax : S2) : Orthonormal ℝ (COB_MB ax) := by
  -- Use DirectSum.IsInternal.collectedBasis_orthonormal
  -- First show that the submodules form an OrthogonalFamily
  have orth_family : OrthogonalFamily ℝ (fun i => submods ax i)
      fun i => (submods ax i).subtypeₗᵢ := by
    intro i j hij v w
    fin_cases i <;> fin_cases j
    · norm_num at hij
    · simp [Submodule.coe_subtypeₗᵢ]
      have h := (Submodule.mem_orthogonal (ax_space ax) v).mp v.property
      have h1 := h w w.property
      rw [real_inner_comm]
      exact h1
    · simp [Submodule.coe_subtypeₗᵢ]

      have h := (Submodule.mem_orthogonal (ax_space ax) w).mp w.property
      exact h v v.property
    · norm_num at hij

  have orth_B_orthonormal : Orthonormal ℝ (orth_B ax) := by
    simp only [orth_B]

    constructor
    · intro i
      fin_cases i
      · simp [Orientation.coe_basisRightAngleRotation]

        have x_B_def : x_B ax = (1/ ‖(x_B_c ax).val‖) • ((x_B_c ax).val) := rfl
        simp only [x_B_def]
        simp only [Submodule.coe_smul]
        rw [norm_smul]
        simp
        have h_nz : (x_B_c ax).val ≠ 0 := by
          intro h
          have : x_B ax = 0 := by
            rw [x_B_def, h, smul_zero]
          exact x_B_nz ax this
        have h_nz_norm : ‖(x_B_c ax).val‖ ≠ 0 := norm_ne_zero_iff.mpr h_nz
        field_simp [h_nz_norm]
        exact (div_eq_one_iff_eq h_nz_norm).mpr rfl



      · simp [Orientation.coe_basisRightAngleRotation]
        have x_B_def : x_B ax = (1/ ‖(x_B_c ax).val‖) • ((x_B_c ax).val) := rfl
        simp only [x_B_def]
        simp only [Submodule.coe_smul]
        rw [norm_smul]
        simp
        have h_nz : (x_B_c ax).val ≠ 0 := by
          intro h
          have : x_B ax = 0 := by
            rw [x_B_def, h, smul_zero]
          exact x_B_nz ax this
        have h_nz_norm : ‖(x_B_c ax).val‖ ≠ 0 := norm_ne_zero_iff.mpr h_nz
        have h_coerce1 : (↑(x_B_c ax) : orth ax) = (x_B_c ax).val := rfl
        have h_coerce2 : ‖(↑((x_B_c ax).val) : R3)‖ = ‖(x_B_c ax).val‖ := rfl
        rw [h_coerce1] at ⊢
        rw [h_coerce2]
        field_simp [h_nz_norm]


    · intro i j hij
      fin_cases i <;> fin_cases j
      · norm_num at hij
      · simp [Orientation.coe_basisRightAngleRotation]
        have h : inner ℝ ((plane_o ax).rightAngleRotation (x_B ax)) (x_B ax) = 0 :=
          (plane_o ax).inner_rightAngleRotation_self (x_B ax)
        rw [real_inner_comm] at h
        exact h
      · simp [Orientation.coe_basisRightAngleRotation]
        exact (plane_o ax).inner_rightAngleRotation_self (x_B ax)
      · norm_num at hij


  have ax_B_orthonormal : Orthonormal ℝ (ax_B ax) := by
    constructor
    · intro i
      fin_cases i
      simp [ax_B]
      simpa [S2] using ax.property
    · intro i j hij
      fin_cases i ; fin_cases j
      norm_num at hij
  have sm_bases_orthonormal : ∀ i, Orthonormal ℝ (sm_bases ax i) := by
    intro i
    fin_cases i
    · exact orth_B_orthonormal
    · exact ax_B_orthonormal
  have collected_orthonormal : Orthonormal ℝ ((internal_pr ax).collectedBasis (sm_bases ax)) :=
    (internal_pr ax).collectedBasis_orthonormal orth_family sm_bases_orthonormal
  rw [COB_MB]
  constructor
  · intro i
    simp [Module.Basis.reindex]
    have h_coe := (internal_pr ax).collectedBasis_coe (sm_bases ax)
    have h_eq : ((internal_pr ax).collectedBasis (sm_bases ax)) (finToSigma i) =
        ↑((sm_bases ax) (finToSigma i).fst (finToSigma i).snd) := by
      exact congr_fun h_coe (finToSigma i)
    rw [← h_eq]
    exact collected_orthonormal.1 (finToSigma i)
  · intro i j hij
    simp [Module.Basis.reindex]
    have h_coe := (internal_pr ax).collectedBasis_coe (sm_bases ax)
    have h_eq_i : ((internal_pr ax).collectedBasis (sm_bases ax)) (finToSigma i) =
        ↑((sm_bases ax) (finToSigma i).fst (finToSigma i).snd) := by
      exact congr_fun h_coe (finToSigma i)
    have h_eq_j : ((internal_pr ax).collectedBasis (sm_bases ax)) (finToSigma j) =
        ↑((sm_bases ax) (finToSigma j).fst (finToSigma j).snd) := by
      exact congr_fun h_coe (finToSigma j)
    rw [← h_eq_i, ← h_eq_j]
    apply collected_orthonormal.2
    intro h
    apply hij
    exact Equiv.injective finToSigma h


noncomputable def COB (ax : S2) : OrthonormalBasis (Fin 3) ℝ R3 :=
  Module.Basis.toOrthonormalBasis (COB_MB ax) (COB_MB_is_ortho ax)

lemma COB_to_basis (ax : S2) : (COB ax).toBasis = (COB_MB ax) := by
  simp [COB]

noncomputable def COB_mat (ax : S2) : MAT := LinearMap.toMatrix Basis3.toBasis (COB ax).toBasis 1

lemma cob_mat_other_repr (ax : S2) : COB_mat ax = (COB ax).toBasis.toMatrix Basis3 := by
  simp [COB_mat]
  exact LinearMap.toMatrix_id_eq_basis_toMatrix Basis3.toBasis (COB ax).toBasis

lemma COB_mat_is_ortho (ax : S2) : COB_mat ax ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [cob_mat_other_repr ax]
  apply OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary


noncomputable def rot_mat (ax : S2) (θ : ℝ) : MAT :=
  let cob := COB_mat ax
  cob⁻¹ * (rot_mat_inner θ) * cob


lemma rot_mat_is_special (ax : S2) (θ : ℝ) : rot_mat ax θ ∈ SO3 := by
  simp [rot_mat]
  have innerspecial := Matrix.mem_specialOrthogonalGroup_iff.mp (rot_mat_inner_is_special θ)
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  have cob_is_orth: (COB_mat ax) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := COB_mat_is_ortho ax
  constructor

  · apply mul_mem
    · apply mul_mem

      · have pprop := (⟨(COB_mat ax), cob_is_orth⟩:Matrix.orthogonalGroup (Fin 3) ℝ )⁻¹.property
        rw [←unitary_invs_coe ] at pprop
        simpa using pprop

    ---
      exact innerspecial.left
    --
    exact cob_is_orth
  --
  simp
  rw [mul_comm]
  rw [←mul_assoc]
  have : Matrix.det (COB_mat ax) * (Matrix.det (COB_mat ax))⁻¹ = 1 := by
    apply mul_inv_cancel₀
    have:  (COB_mat ax).det = 1 ∨ (COB_mat ax).det = -1 := by
      rw [cob_mat_other_repr]
      rw [←Module.Basis.det_apply]
      have detlem: (COB ax).toBasis.det Basis3.toBasis = (1:ℝ) ∨
        (COB ax).toBasis.det Basis3.toBasis = (-1:ℝ) :=
        OrthonormalBasis.det_to_matrix_orthonormalBasis_real (COB ax) Basis3
      exact detlem
    by_contra eqz
    rw [eqz] at this
    simp at this

  rw [this]
  simp
  exact innerspecial.right


noncomputable def rot (ax : S2) (θ : ℝ) : SO3 := ⟨rot_mat ax θ, rot_mat_is_special ax θ⟩

lemma triv_rot (ax : S2) : rot ax 0 = 1 := by
  simp [rot]
  simp [rot_mat]
  have inner_eq_1: rot_mat_inner 0 = (1: MAT) := by
    simp [rot_mat_inner]
    simp [Matrix.one_fin_three]
  simp [inner_eq_1]
  set C:= COB_mat ax with Cdef
  have isorth: C ∈ Matrix.orthogonalGroup (Fin 3) ℝ := COB_mat_is_ortho ax
  let el := (⟨C, isorth⟩: Matrix.orthogonalGroup (Fin 3) ℝ)
  have cdef: C = el.val := by rfl
  have pr := (el⁻¹).property
  rw [cdef]
  rw [unitary_invs_coe]
  simp

lemma rot_mat_inner_comp_add (s t : ℝ) :
  rot_mat_inner s * rot_mat_inner t = rot_mat_inner (s + t) := by
  simp [rot_mat_inner]
  constructor
  · constructor
    · rw [Real.cos_add]
      ring
    · rw [Real.sin_add]
      ring
  · constructor
    · rw [Real.sin_add]
    · rw [Real.cos_add]
      ring


lemma rot_mat_comp_add (ax : S2) (s t : ℝ) : rot_mat ax s * rot_mat ax t = rot_mat ax (s + t) := by
  simp [rot_mat]
  rw [←mul_assoc ((COB_mat ax)⁻¹ * rot_mat_inner s * COB_mat ax)]
  rw [←mul_assoc ((COB_mat ax)⁻¹ * rot_mat_inner s * COB_mat ax)]
  have :COB_mat ax * (COB_mat ax)⁻¹ = 1 := by
    set el := COB_mat ax
    have : el ∈ Matrix.orthogonalGroup (Fin 3) ℝ:= by exact COB_mat_is_ortho ax
    let E: Matrix.orthogonalGroup (Fin 3) ℝ:= ⟨el, this⟩
    change E.val * E.val⁻¹ = 1
    rw [unitary_invs_coe]
    simp

  rw [mul_assoc ((COB_mat ax)⁻¹ * rot_mat_inner s )]
  rw [this]
  simp
  rw [mul_assoc (COB_mat ax)⁻¹]
  rw [rot_mat_inner_comp_add]


lemma rot_comp_add (ax : S2) (s t : ℝ) : f (rot ax s) ∘ f (rot ax t) =
  (f (rot ax (s + t)) : R3 → R3) := by
  funext w
  simp [f]
  rw [smul_smul]
  simp [rot]
  simp [rot_mat_comp_add]


lemma rot_pow_lemma (ax : S2) (θ : ℝ) (N : ℕ) :
  ((f (rot ax θ)) : R3 → R3)^[N] = ((f (rot ax ((N : ℝ) * θ))) : R3 → R3) := by
  induction N with
  | zero =>
    simp
    simp [triv_rot]
    funext w
    simp [f]
  | succ n pn =>
    rw [Function.iterate_succ]
    rw [pn]
    rw [rot_comp_add]
    have : ↑n * θ + θ = ↑(n + 1) * θ := by
      norm_num
      linarith
    rw [this]



lemma rot_iso_pow_lemma (ax : S2) (θ : ℝ) (N : ℕ) :
  (rot_iso ax θ)^[N] = (rot_iso ax (N * θ)) := by
  induction N with
  | zero =>
    simp
    rw [triv_rot_iso]
    simp
  | succ n pn =>
    rw [Function.iterate_succ]
    rw [pn]
    funext w
    rw [Function.comp_apply]
    rw [rot_iso_comp]
    have : ↑n * θ + θ = ↑(n + 1) * θ := by
      norm_num
      linarith
    rw [this]


theorem orth_toMatrix_mulVec_repr (B C : OrthonormalBasis (Fin 3) ℝ R3) (f : R3 →ₗ[ℝ] R3)
    (x : R3) : Matrix.mulVec (LinearMap.toMatrix B.toBasis C.toBasis f) (B.repr x).ofLp =
    (C.repr (f x)).ofLp := by
    ext i
    rw [← Matrix.toLin'_apply, LinearMap.toMatrix, LinearEquiv.trans_apply, Matrix.toLin'_toMatrix',
    LinearEquiv.arrowCongr_apply]
    simp

lemma inner_as_to_matrix_MB (ax : S2) : rot_mat_inner T =
  LinearMap.toMatrix (COB_MB ax) (COB_MB ax) (rot_iso ax T).toLinearMap := by
  -- Use block_repr to get the blockDiagonal' representation
  -- LinearMap.toMatrix with reindexed basis equals reindexing the original matrix
  have toMatrix_reindex : LinearMap.toMatrix (COB_MB ax) (COB_MB ax) (rot_iso ax T).toLinearMap =
    Matrix.reindex finToSigma.symm finToSigma.symm (LinearMap.toMatrix
      ((internal_pr ax).collectedBasis (sm_bases ax))
      ((internal_pr ax).collectedBasis (sm_bases ax))
      (rot_iso ax T).toLinearMap) := by
    ext i j
    simp [LinearMap.toMatrix_apply, COB_MB, Matrix.reindex_apply]
  rw [toMatrix_reindex]


  have block_eq := block_repr ax T
  rw [block_eq]

  ext i j
  simp only [Matrix.reindex_apply, rot_mat_inner, finToSigma]
  fin_cases i <;> fin_cases j <;> rfl

lemma inner_as_to_matrix (ax : S2) : rot_mat_inner T =
  LinearMap.toMatrix (COB ax).toBasis (COB ax).toBasis (rot_iso ax T).toLinearMap := by
  rw [COB_to_basis ax]
  exact inner_as_to_matrix_MB ax


lemma same_action (ax : S2) (s : R3) : rot ax T • s = (rot_iso ax T) s := by
  simp only [HSMul.hSMul, SMul.smul]
  simp [rot]

  simp [rot_mat]
  rw [←Matrix.mulVec_mulVec]
  rw [←Matrix.mulVec_mulVec]

  simp [COB_mat]
  have sreprof: s = Basis3.repr s := by
    simp [Basis3]
    rfl

  rw [sreprof]
  rw [←mul_assoc ((LinearMap.toMatrix Basis3.toBasis (COB ax).toBasis) 1)⁻¹]
  rw [←Matrix.mulVec_mulVec]
  rw [orth_toMatrix_mulVec_repr Basis3 (COB ax) (1: R3 →ₗ[ℝ] R3) ]
  simp
  rw [←Matrix.mulVec_mulVec]

  rw [inner_as_to_matrix]


  rw [orth_toMatrix_mulVec_repr  (COB ax) (COB ax)  (rot_iso ax T).toLinearMap ]
  simp


  have : ((LinearMap.toMatrix Basis3.toBasis (COB ax).toBasis) 1)⁻¹ =
  (LinearMap.toMatrix (COB ax).toBasis Basis3.toBasis 1) := by

    have :  (LinearMap.id: (R3 →ₗ[ℝ] R3)) = 1 := rfl
    rw [←this]
    rw [LinearMap.toMatrix_id_eq_basis_toMatrix Basis3.toBasis (COB ax).toBasis]
    rw [LinearMap.toMatrix_id_eq_basis_toMatrix (COB ax).toBasis Basis3.toBasis]

    have := Module.Basis.invertibleToMatrix (COB ax).toBasis Basis3.toBasis
    symm
    set M12 := (Basis3.toBasis.toMatrix (COB ax).toBasis )  with M12def
    set M21 := ((COB ax).toBasis.toMatrix Basis3.toBasis)  with M21def

    rw [←mul_one M12]
    have idd: 1 = M21 * M21⁻¹  := by
      simp
    rw [idd]
    rw [←mul_assoc]
    nth_rewrite 2 [←one_mul M21⁻¹]
    apply congrArg (fun x ↦ x * M21⁻¹)
    rw [M12def, M21def]
    set B1 := Basis3.toBasis
    set B2 := (COB ax).toBasis
    rw [Module.Basis.toMatrix_mul_toMatrix_flip]

  rw [this]

  rw [orth_toMatrix_mulVec_repr  (COB ax) Basis3 (1: R3 →ₗ[ℝ] R3) ]
  simp
  simp [Basis3]
  rfl
end TilleyBT

-- Adapted from BanachTarski/GeometricUtils.lean.
namespace TilleyBT
/-- Here we define `orbit`, the `Bad` set, and the parametrized families `rot` and `rot_iso`
(defined and developed in the module Rot.lean) and `skew_rot`
Crucially we prove that there are only countably many "Bad" "rot"s and "skew_rot"s.
We work with `rot_iso` whenever possible, and only convert to a statement about `rot`
at the end (using the `same_action` lemma).

We also define as well as some geometric objects used by the main theorems
like ball and cone, and the group G3 of isometries.

We also prove some "obvious" things like that SO(3) is contained in G3 (the group of isometries)
and some lemmas about cardinality of sets. -/

----

-- Section Goal:
--lemma s2_uncountable : Uncountable (S2)

-- The interval [0, π/2]
def IccT := {x: ℝ // x ∈ (Set.Icc (0 : ℝ) (Real.pi/2 : ℝ))}

instance interval_uncountable : Uncountable IccT := by
  by_contra notunc
  have type_countable:_ := not_uncountable_iff.mp notunc
  have icc_countable :_:= Set.countable_coe_iff.mp type_countable
  have bad :_ := Cardinal.Real.Icc_countable_iff.mp icc_countable
  linarith [Real.pi_pos]

noncomputable def to_s2_r3 : IccT → R3 := fun θ ↦ to_R3 ![Real.cos θ.val, Real.sin θ.val, 0]

def is_s2 (θ : IccT) : to_s2_r3 θ ∈ S2 := by
  simp [to_s2_r3]
  simp [S2]
  simp [to_R3]
  simp [norm]
  norm_num
  rw [Fin.sum_univ_three]
  norm_num
  simp

noncomputable def to_s2 : IccT → S2 := fun θ ↦ ⟨to_s2_r3 θ, is_s2 θ⟩

lemma ih : Function.Injective to_s2 := by
  simp [Function.Injective]
  intro a b haeqhb
  simp [to_s2, to_s2_r3] at haeqhb
  simp [to_R3] at haeqhb
  have ios:_:= Real.injOn_sin
  simp [Set.InjOn] at ios
  have ap:_ := a.property
  have bp:_ := b.property
  simp only [Set.Icc] at ap
  have c1 :_:= (Set.mem_setOf.mp ap).left
  have c2 :_:= (Set.mem_setOf.mp ap).right
  have c1 :_:= (Set.mem_setOf.mp bp).left
  have c2 :_:= (Set.mem_setOf.mp bp).right
  have a1: -(Real.pi / 2) ≤ a.val := by linarith
  have a2: a.val ≤ (Real.pi / 2)  := by linarith
  have b1: -(Real.pi / 2) ≤ b.val := by linarith
  have b2: b.val ≤ (Real.pi / 2)  := by linarith
  exact Subtype.ext (ios a1 a2 b1 b2 haeqhb.right)

lemma s2_uncountable : Uncountable (S2) := by
  apply Function.Injective.uncountable ih

lemma lb_card_s2 : Cardinal.aleph0 < Cardinal.mk S2 := Cardinal.aleph0_lt_mk_iff.mpr s2_uncountable

---
--  Section Goal.
-- lemma rot_containment_general (axis : S2) (subset_of_s2 : S ⊆ S2) :-
--(∀r : ℝ, (orbit (rot axis r) S ⊆ S2))


abbrev MAT1 := Matrix (Fin 3) (Fin 1) ℝ

def v2m (v : R3_raw) : MAT1 := !![(v 0); (v 1); (v 2);]

lemma dot_as_matmul (u v : R3_raw) : u  ⬝ᵥ v = (((v2m u).transpose) * (v2m v)) 0 0 := by
  simp only [dotProduct]
  simp only [v2m]
  simp only [Matrix.mul_apply]
  rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_three]
  simp


lemma v2m_equiv (M : MAT) (v : R3_raw) : v2m (Matrix.mulVec M v) = M * (v2m v) := by
  simp [v2m]
  ext i j
  fin_cases j
  fin_cases i
  <;> simp
  <;> simp only [Matrix.mul_apply]
  <;> simp only [Matrix.mulVec]
  <;> simp only [dotProduct]
  <;> rw [Fin.sum_univ_three]
  <;> rw [Fin.sum_univ_three]
  <;> simp

lemma dp_nonneg (v : R3_raw) : v ⬝ᵥ v ≥ 0 := by
  simp [dotProduct]
  rw [Fin.sum_univ_three]
  repeat rw [←sq]
  apply add_nonneg
  · apply add_nonneg
    · exact sq_nonneg (v 0)
    · exact sq_nonneg (v 1)
  · exact sq_nonneg (v 2)

lemma so3_cancel_lem {g : SO3} : (g.val.transpose) * g = 1 := by
  have g_special:_:= g.property
  simp only [SO3] at g_special
  rw [Matrix.mem_specialOrthogonalGroup_iff] at g_special
  rw [Matrix.mem_orthogonalGroup_iff] at g_special
  have sss:_:= Matrix.inv_eq_right_inv g_special.left
  have isinv : Invertible g.val := by
    apply invertibleOfRightInverse
    exact g_special.left

  have triv : (g.val)⁻¹ * g.val = 1 := by
    exact Matrix.inv_mul_of_invertible g.val

  rw [sss] at triv
  exact triv

lemma so3_fixes_norm : ∀g : SO3, ∀x : R3, ‖g • x‖ = ‖x‖ := by
  intro g x
  rw [norm_eq_sqrt_real_inner]

  rw [norm_eq_sqrt_real_inner]

  apply congrArg

  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp

  change ((Matrix.mulVec g x.ofLp): R3_raw) ⬝ᵥ ((Matrix.mulVec g x.ofLp): R3_raw) = ‖x‖ ^ 2

  let P : R3_raw := (g : MAT).mulVec x.ofLp

  rw [dot_as_matmul]

  rw [v2m_equiv]
  rw [Matrix.transpose_mul]
  rw [Matrix.mul_assoc]
  nth_rewrite 2 [←Matrix.mul_assoc]

  rw [so3_cancel_lem]

  simp
  rw [←dot_as_matmul]

  rw [norm_eq_sqrt_real_inner]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp
  rw [Real.sq_sqrt]
  exact dp_nonneg x.ofLp


lemma so3_fixes_s2 : ∀g : SO3, (f g) '' S2 ⊆ S2 := by
  intro g z
  simp
  intro x
  simp [S2]
  intro lhs1 lhs2
  rw [←lhs2]
  simp [f]
  rw [so3_fixes_norm g]
  exact lhs1


lemma triv_so3 : (f (1 : SO3)) = (fun x : R3 ↦ x) := by
  ext x
  simp [f]

def orbit {X : Type*} {G : Type*} [Group G] [MulAction G X] (g : G) (S : Set X) : Set X :=
⋃ i, (f g)^[i] '' S


lemma rot_containment_S2 : ∀ {axis : S2} {θ : ℝ}, (f (rot axis θ)) '' S2 ⊆ S2 := by
  intro axis θ
  exact so3_fixes_s2 (rot axis θ)

lemma rot_containment_general (axis : S2) (subset_of_s2 : S ⊆ S2) :
  (∀r : ℝ, (orbit (rot axis r) S ⊆ S2)) := by
  intro r
  simp [orbit]
  intro i
  induction i with
  | zero =>
    simp
    exact subset_of_s2
  | succ i pi =>
    intro s s_in_S
    simp
    rw [←Function.iterate_succ_apply]
    rw [Function.iterate_succ_apply']
    let w := ((f (rot axis r))^[i] s)
    have lem: w ∈ S2 := by
      exact pi s_in_S
    have mem:f (rot axis r) w ∈ f (rot axis r) '' S2 := Set.mem_image_of_mem (f (rot axis r)) lem
    have lem2: f (rot axis r) w ∈ S2 := rot_containment_S2 mem
    exact lem2

--------


-- Section Goal:
-- Define `Bad` and prove
-- lemma countable_bad_rots : ∀S : Set R3, ∀ axis : S2,
--  S ⊆ S2 ∧ Countable S ∧ (axis.val ∉ S ∧ -axis.val ∉ S)  →
--  Countable (Bad (rot axis) S)

def BadEl {X : Type*} {G : Type*} [Group G] [MulAction G X] (g : G) (S : Set X) : Prop :=
  ∃n : ℕ, n > 0 ∧ ∃s ∈ S, (f g)^[n] s ∈ S

def Bad {X : Type*} {G : Type*} [Group G] [MulAction G X] (F : ℝ → G) (S : Set X) : Set ℝ :=
{θ : ℝ | (BadEl (F θ) S)}


lemma collapse_iter {X : Type*} {G : Type*} [Group G] [MulAction G X] (g h : G) (n : ℕ) :
-- Note: ` (f (g * g * h⁻¹))^[n] = (f h) ∘ (f g)^[n] ∘ (f (h⁻¹))
(@f X G _ _ (h * g * h⁻¹))^[n] = (@f X G _ _ h) ∘ (@f X G _ _ g) ^[n] ∘ (@f X G _ _ (h⁻¹)) := by
  induction n with
  | zero =>
    simp
    ext x
    simp [f]
  | succ k ih =>
    ext x
    simp
    rw [ih]
    simp [f]
    apply congrArg
    rw [smul_smul]
    rw [←mul_assoc]
    rw [←mul_assoc]
    simp
    rw [←smul_smul]


lemma conj_bad_el {X : Type*} {G : Type*} [Group G] [MulAction G X] (g h : G) (S : Set X) :
   (BadEl g S) ↔ (BadEl (h * g * h⁻¹) ((f h) '' S)) := by
    constructor
    · intro lhs
      simp [BadEl] at lhs
      simp [BadEl]
      obtain ⟨n, npos, s, sinS, ps⟩ := lhs
      use n
      constructor
      · exact npos
      · rw [collapse_iter]
        use s
        constructor
        · exact sinS
        · simp [f]
          exact ps
    · intro lhs
      simp [BadEl] at lhs
      simp [BadEl]
      obtain ⟨n, npos, s, sinS, ps⟩ := lhs
      use n
      constructor
      · exact npos
      · rw [collapse_iter] at ps
        simp [f] at ps
        use s


def BadAtN {X : Type*} {G : Type*} [Group G] [MulAction G X] (F : ℝ → G) (S : Set X) (s t : S)
  (n : ℕ) : Set ℝ :=
  {θ : ℝ | (f (F θ))^[n+1] s.val = t.val}

def BadAtN_rot (ax : S2) (S : Set R3) (s t : S) (n : ℕ) : Set ℝ :=
  {θ : ℝ | (f (rot ax θ))^[n+1] s.val = t.val}


def BadAtN_rot_iso (ax : S2) (S : Set R3) (s t : S) (n : ℕ) : Set ℝ :=
  {θ : ℝ | (rot_iso ax θ)^[n+1] s.val = t.val}


lemma rot_iso_comp_add (ax : S2) (t1 t2 : ℝ) :
  (rot_iso ax t1) ∘ (rot_iso ax t2) = (rot_iso ax (t1 + t2)) := by
    funext w
    simp [rot_iso]
    exact rot_by_parts_comp ax t1 t2

lemma rot_iso_power_lemma (axis : S2) (r : ℝ) (n : ℕ) :
(rot_iso axis r)^[n] = (rot_iso axis ((n: ℝ)*r)) := by
  induction n with
  | zero =>
    simp
    rw [triv_rot_iso axis]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ']
    rw [ih]
    rw [rot_iso_comp_add ]
    apply congrArg
    apply congrArg

    simp only [Nat.cast_add, Nat.cast_one]
    linarith

lemma rot_iso_fixed_gen (axis : S2) (v w : R3) :
(((operp axis v) ≠ 0) ) ∧ (rot_iso axis t) v = w →
  ∃k : ℤ, t = (ang_diff axis v w).toReal + (k : ℝ) * 2 * Real.pi := by

    rintro ⟨nzv, lhs⟩

    simp [rot_iso] at lhs
    simp [rot_by_parts] at lhs
    apply congrArg (operp axis) at lhs
    rw [operp_add] at lhs
    rw [operp_up] at lhs
    rw [operp_spar] at lhs
    simp at lhs
    simp [rot_iso_plane_to_st] at lhs
    simp [rot_iso_plane_equiv] at lhs
    simp [ang_diff]
    have l2:  (1:ℝ) • ((plane_o axis).rotation ↑t) (operp axis v) = operp axis w  := by
      simp
      exact lhs

    have nzw : (operp axis w) ≠ 0 := by
      by_contra iszer
      rw [iszer] at lhs
      simp at lhs
      exact nzv lhs

    --
    have  : (plane_o axis).oangle (operp axis v) (operp axis w) = ↑t := by

      apply ((plane_o axis).oangle_eq_iff_eq_pos_smul_rotation_of_ne_zero nzv nzw ↑t).mpr
      use 1
      constructor
      · simp
      exact l2.symm
    rw [this]
    rw [Real.Angle.toReal_coe]

    use (toIocDiv Real.two_pi_pos (-Real.pi) t )
    -- theorem toIcoMod_add_toIcoDiv_zsmul (a b : α) : toIcoMod hp a b + toIcoDiv hp a b • p = b
    have : toIocMod Real.two_pi_pos (-Real.pi) t +
      toIocDiv Real.two_pi_pos (-Real.pi) t • (2 * Real.pi) = t  := by
        apply toIocMod_add_toIocDiv_zsmul

    symm
    rw [zsmul_eq_mul] at this
    rw [mul_assoc]
    exact this



lemma rot_iso_fixed (axis : S2) (v : R3) :
  ((operp axis v) ≠ 0) ∧ (rot_iso axis t) v = v → ∃k : ℤ, t = k * 2 * Real.pi := by
  intro ⟨nzv, eqq⟩
  have :_:= rot_iso_fixed_gen axis v v ⟨nzv, eqq⟩
  have z: (ang_diff axis v v) = 0 := by
    simp [ang_diff]
  rw [z] at this
  simp at this
  exact this


lemma BadAtN_rot_iso_equiv (axis : S2) : ∀S : Set R3, ∀(s t : S), ∀n : ℕ, S ⊆ S2 →
  (operp axis s) ≠ 0 → (BadAtN_rot_iso axis S s t n) ⊆
  {θ : ℝ | ∃k : ℤ, ((n + 1 : ℝ) * θ) = k * (2 * Real.pi) + (ang_diff axis s t).toReal} := by
  rintro S s t n s_sub_s2 nzs
  simp [BadAtN_rot_iso]
  intro θ
  rw [←Function.iterate_succ_apply ((rot_iso axis θ)) n s.val]


  rw [rot_iso_power_lemma]
  intro lhs
  have :_:= rot_iso_fixed_gen axis s t ⟨nzs, lhs⟩
  obtain ⟨k, pk⟩ := this
  use k
  simp at pk
  rw [pk]
  linarith

lemma same_bad (ax : S2) (S : Set R3) (s t : S) (n : ℕ) :
BadAtN_rot ax S s t n = BadAtN_rot_iso ax S s t n := by
  simp [BadAtN_rot, BadAtN_rot_iso]
  ext θ
  simp
  rw [←Function.iterate_succ_apply]
  rw [←Function.iterate_succ_apply]
  rw [rot_pow_lemma]
  rw [rot_iso_pow_lemma]
  simp
  simp [f]
  set T := (↑n + 1) * θ  with Tdef
  rw [same_action ax]


def BadAt {X : Type*} {G : Type*} [Group G] [MulAction G X] (F : ℝ → G) (S : Set X) (s t : S) :
  Set ℝ :=
  ⋃ n : ℕ,  BadAtN F S s t n

lemma bad_as_union {X : Type*} {G : Type*} [Group G] [MulAction G X] (F : ℝ → G) (S : Set X) :
  Bad F S = (⋃ s :S, ⋃ t : S, (BadAt F S s t)) := by
    simp only [Bad]
    ext x
    constructor
    · intro lhs
      simp at lhs
      simp [BadEl] at lhs
      obtain ⟨n, ⟨npos, ⟨s, sinS, ps⟩⟩⟩ := lhs
      simp
      use s
      use sinS
      use (f (F x))^[n] s
      use ps
      simp [BadAt]
      use n-1
      simp [BadAtN]
      have nform: n.pred.succ = n := by
        apply Nat.succ_pred
        linarith

      rw [←nform]
      simp
    · intro lhs
      simp [BadAt] at lhs
      simp [BadEl]
      obtain ⟨s, sinS, t, tinS, pst⟩ := lhs
      obtain ⟨n, xinbadat⟩ := pst
      use n + 1
      constructor
      · simp
      · use s
        constructor
        · exact sinS
        · simp [BadAtN] at xinbadat
          rw [Function.iterate_succ]
          simp
          rw [xinbadat]
          exact tinS



lemma bad_as_union_rot (axis : S2) : ∀S : Set R3, S ⊆ S2 →
  Bad (rot axis) S = ⋃ s :S, ⋃ t : S, ⋃ n : ℕ, BadAtN (rot axis) S s t n  := by
  intro S s_sub_s2
  rw [bad_as_union]
  simp [BadAt]


lemma BadAtN_rot_iso_countable (axis : S2) (S : Set R3) : ∀ (s t : S),
(S ⊆ S2 ∧ (axis.val ∉ S ∧ -axis.val ∉ S)) →
(BadAtN_rot_iso axis S s t n).Countable := by

    rintro s t ⟨s_sub_s2, axis_nin_s⟩
    have better:
      {θ : ℝ | ∃k : ℤ, ((n + 1 : ℝ) * θ) =
        k * (2 * Real.pi) + (ang_diff axis s t).toReal}.Countable := by


      let foo (k : ℤ) := ((k : ℝ) * (2 * Real.pi) + (ang_diff axis s t).toReal)/ (n + 1 : ℝ)
      have imlem : {θ | ∃ k : ℤ, (↑n + 1) * θ =
        ↑k * (2 * Real.pi) + ↑(ang_diff axis ↑s ↑t).toReal} =
        foo '' (Set.univ: Set ℤ) := by

        ext t
        simp
        simp [foo]
        field_simp
        constructor
        · intro lhs
          obtain ⟨k, pk⟩ := lhs
          use k
          rw [pk]
          linarith
        · intro lhs
          obtain ⟨k, pk⟩ := lhs
          use k
          rw [←pk]
          simp
          linarith

      rw [imlem]
      apply Set.Countable.image
      exact Set.countable_univ

    have nzs : (operp axis s) ≠ 0 := by
      by_contra bad
      simp [operp] at bad
      simp [orth] at bad
      apply  Submodule.mem_span_singleton.mp at bad
      obtain ⟨a, pa⟩ := bad
      have paold := pa
      apply congrArg (‖·‖) at pa
      simp [norm_smul] at pa
      have ins2:_:= s_sub_s2 s.property
      simp only [S2] at ins2
      simp only [Metric.sphere] at ins2
      simp at ins2
      rw [ins2 ] at pa
      have axis_norm : ‖axis.val‖ = 1 := by simpa [S2] using axis.property
      rw [axis_norm, mul_one] at pa
      rcases eq_or_eq_neg_of_abs_eq pa with pos | neg
      · rw [pos] at paold
        simp at paold
        rw [paold] at axis_nin_s
        simp at axis_nin_s
      · rw [neg] at paold
        simp at paold
        rw [paold] at axis_nin_s
        simp at axis_nin_s


    have sub:_ := BadAtN_rot_iso_equiv axis S s t n s_sub_s2 nzs

    exact better.mono sub

lemma countable_bad_rots : ∀S : Set R3, ∀ axis : S2,
  S ⊆ S2 ∧ Countable S ∧ (axis.val ∉ S ∧ -axis.val ∉ S)  →
  Countable (Bad (rot axis) S) := by

  rintro S axis ⟨s_sub_s2, countable_s, noaxes⟩

  rw [bad_as_union_rot axis S s_sub_s2]
  apply Set.countable_iUnion
  intro s
  apply Set.countable_iUnion
  intro t
  apply Set.countable_iUnion
  intro n
  change (BadAtN_rot axis S s t n).Countable
  rw [same_bad]
  exact BadAtN_rot_iso_countable axis S s t ⟨s_sub_s2, noaxes⟩


--------

-- Section Goals:
-- Define the isometry group G3 and define an embedding of SO(3) into it.

def ToEquivSO3 (g : SO3) : R3 ≃ R3 :=
  let lin_eq := Matrix.toLinearEquiv' g.val (so3_has_inv g)
  {
    toFun := fun x : R3 => to_R3 (lin_eq.toFun x.ofLp)
    invFun := fun x : R3 => to_R3 (lin_eq.invFun x.ofLp)
    left_inv := by
      intro x
      simp only [to_R3]
      rw [lin_eq.left_inv]
    right_inv := by
      intro x
      simp only [to_R3]
      rw [lin_eq.right_inv]
  }

-- Group of Isometries of R3.
abbrev G3 := R3 ≃ᵢ R3


lemma so3_diff_lin (g : SO3) (x y : R3) : ((g • x) -  g • y) =  g • (x - y) := by
  simp only [HSMul.hSMul, SMul.smul]
  simp
  rw [←WithLp.toLp_sub]
  apply congrArg
  simp [Matrix.mulVec_sub]


lemma isometry_of_so3 (g : SO3) : Isometry ((f g) : R3 → R3) := by
  simp [Isometry]
  intro x y
  rw [edist_dist]
  rw [edist_dist]
  apply congrArg
  simp [f]
  rw [dist_eq_norm_sub]
  rw [so3_diff_lin]
  rw [so3_fixes_norm]
  rw [←dist_eq_norm_sub]

def SO3_into_G3 : SO3 → G3 := fun (g : SO3) ↦ ⟨(ToEquivSO3 g), isometry_of_so3 g⟩



def SO3_in_G3 : Subgroup G3 where
  carrier: Set G3 := SO3_into_G3 '' (Set.univ: Set SO3)
  mul_mem' := by
    intro x y xinDom yinDom
    simp [SO3_into_G3] at *
    obtain ⟨ax, bx, pabx⟩ := xinDom
    obtain ⟨ay, bi, paby⟩ := yinDom
    let p := ax * ay
    use p
    have memprod: p ∈ SO3 := SO3.mul_mem bx bi
    use memprod
    simp [p]
    rw [←pabx]
    rw [←paby]
    apply IsometryEquiv.ext_iff.mpr
    intro z
    simp
    simp [ToEquivSO3]
    apply congrArg
    simp [to_R3]



  one_mem' := by
    simp
    use 1
    use SO3.one_mem
    simp [SO3_into_G3]
    apply IsometryEquiv.ext_iff.mpr
    intro z
    simp
    simp [ToEquivSO3]
    simp [to_R3]


  inv_mem' := by
    intro x xinDom
    simp [SO3_into_G3] at *
    obtain ⟨ax, bx, pabx⟩ := xinDom
    use ax⁻¹
    have invax : Invertible ax := so3_has_inv ⟨ax, bx⟩
    have rws: ax⁻¹ ∈ SO3 := so3_closed_under_inverse ax bx
    use rws
    rw [←pabx]
    apply eq_inv_iff_mul_eq_one.mpr
    apply IsometryEquiv.ext_iff.mpr
    simp
    intro y
    simp [ToEquivSO3]
    simp [to_R3]


def hmo : SO3 →* SO3_in_G3 := {

  toFun:= fun (g : SO3) ↦ ⟨SO3_into_G3 g, (by apply Subgroup.mem_carrier.mp; simp [SO3_in_G3])⟩

  map_one' := by
    simp [SO3_into_G3]
    apply IsometryEquiv.ext_iff.mpr
    intro x
    simp
    simp [ToEquivSO3]
    simp [to_R3]

  map_mul' := by
    intro x y
    simp [SO3_into_G3]
    apply IsometryEquiv.ext_iff.mpr
    intro z
    simp
    simp [ToEquivSO3]
    apply congrArg
    simp [to_R3]
}

theorem hmo_is_injective : Function.Injective hmo  := by
  simp [Function.Injective]
  intro a pa b pb eq_images
  simp [hmo] at eq_images
  simp [SO3_into_G3] at eq_images
  simp [ToEquivSO3] at eq_images
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let vlp := to_R3 v
  let fa := (fun x:R3 ↦ to_R3 (a.mulVec x.ofLp))
  let fb := (fun x:R3 ↦ to_R3 (b.mulVec x.ofLp))
  have eqf: fa = fb := eq_images.left
  have eqim:_:=  congrFun eqf vlp
  simp [fa, fb] at eqim
  simp [vlp] at eqim
  simp [to_R3] at eqim
  exact eqim


theorem hmo_is_surjective : Function.Surjective hmo  := by
  simp [Function.Surjective]
  intro a pa
  simp [SO3_in_G3] at pa
  simp [hmo]
  exact pa

theorem hmo_is_bijective : Function.Bijective hmo := ⟨hmo_is_injective, hmo_is_surjective⟩

noncomputable def SO3_to_G3_iso_forward_equiv := Equiv.ofBijective hmo hmo_is_bijective

noncomputable def SO3_embed_G3 : SO3 ≃* SO3_in_G3 :=
  MulEquiv.mk' SO3_to_G3_iso_forward_equiv hmo.map_mul'



-- Given by function evaluation
noncomputable instance : MulAction G3 R3 where
  smul g v := g v
  one_smul v := by
    have lem : (1:G3) v = v := by
      rw [IsometryEquiv.coe_one]
      simp
    exact lem
  mul_smul x y v := by
    have lem: (y.trans x) v = x (y v) := by simp
    exact lem

lemma SO3_G3_action_equiv : (∀x : R3, ∀g : SO3, (SO3_into_G3 g) • x  = g • x) := by
  intro x g; rfl

-------------------------
-- Section Goal:
-- Misc. lemmas about balls and cones.

def B3 : Set R3 := Metric.closedBall (0 : R3) 1
def B3min : Set R3 := B3 \ {0}

def S2_sub := {S : Set R3 // S ⊆ S2}
def cone (S : S2_sub) := {x : R3 | ∃ (s : ℝ) (v : R3), (x = s • v) ∧ (v ∈ S.val) ∧ (0 < s)}
def trunc_cone (S : S2_sub) := cone S ∩ B3

lemma b3min_is_trunc_cone_s2 : B3min = trunc_cone ⟨S2, by simp⟩ := by
  ext x
  constructor
  · intro xinb3min
    simp [trunc_cone]
    constructor
    · simp [B3min, B3] at xinb3min
      use ‖x‖, ‖x‖⁻¹ • x
      constructor
      · rw [smul_inv_smul₀]
        by_contra znorm
        simp at znorm
        exact xinb3min.right znorm
      · constructor
        · simp [S2]
          simp [norm_smul]
          apply inv_mul_cancel₀
          by_contra zeronorm
          simp at zeronorm
          exact xinb3min.right zeronorm
        · by_contra bad
          simp at bad
          exact xinb3min.right bad
    · exact xinb3min.left
  · intro xintcone
    simp [B3min, B3]
    simp [trunc_cone] at xintcone
    obtain ⟨s, v, psv⟩ := xintcone.left
    rw [psv.left]
    simp [norm_smul]


    have nveq1: ‖v‖ = 1 := by
      by_contra notone
      have bad: _:= psv.right.left
      simp [S2] at bad
      absurd notone bad
      trivial

    rw [nveq1]
    simp
    constructor
    · apply abs_le.mpr
      constructor
      · linarith
      · simp [B3] at xintcone
        rw [psv.left] at xintcone
        simp [norm_smul] at xintcone
        rw [nveq1] at xintcone
        simp at xintcone
        apply le_of_abs_le
        exact xintcone.right
    · constructor
      · by_contra sz
        rw [sz] at psv
        simp at psv
      · by_contra eqz
        rw [eqz] at nveq1
        simp at nveq1


lemma trunc_cone_sub_ball (S : S2_sub) : trunc_cone S ⊆ B3min  := by
  simp [trunc_cone]
  rintro x ⟨xinl, xinr⟩
  simp [B3min]
  constructor
  · exact xinr
  simp [cone] at xinl
  obtain ⟨s,v, psv⟩ := xinl
  by_contra xzero
  rw [xzero] at psv
  have  sprop:_:= S.prop
  have :_:=sprop psv.right.left
  simp [S2] at this
  have bad:_:= eq_zero_or_eq_zero_of_smul_eq_zero (psv.left).symm
  rcases bad with sb | vb
  · linarith
  · rw [vb] at this
    simp at this


lemma cone_lemma (S : S2_sub) : ∀ x : R3, x ∈ cone S ↔ (normed x ∈ S.val) := by
  intro x
  constructor
  · intro lhs
    simp [cone] at lhs
    obtain ⟨s, v, psv⟩ := lhs
    simp [normed]
    have nveq1: ‖v‖ = 1 := by
      by_contra notone
      have bad: _:= S.prop psv.right.left
      simp [S2] at bad
      absurd notone bad
      trivial

    have isv: ‖x‖⁻¹ • x = v := by
      rw [psv.left]
      simp [norm_smul]
      rw [nveq1]
      simp
      simp [abs_of_pos psv.right.right]
      apply inv_smul_smul₀
      linarith
    rw [isv]
    exact psv.right.left
  · intro normed_in_S
    have normnotzero: ‖x‖ ≠ 0 := by
      by_contra iszero
      simp [normed] at normed_in_S
      rw [iszero] at normed_in_S
      simp at normed_in_S
      have sprop:_:= S.prop
      have bad:_:=sprop normed_in_S
      simp [S2] at bad
    simp [cone]
    simp [normed] at normed_in_S
    use ‖x‖, ‖x‖⁻¹ • x
    constructor
    · rw [smul_inv_smul₀]
      exact normnotzero
    · constructor
      · exact normed_in_S
      · by_contra bad
        simp at bad
        rw [bad] at normnotzero
        simp at normnotzero

lemma trunc_cone_lemma (S : S2_sub) : ∀ x : R3, x ∈ trunc_cone S → (normed x ∈ S.val) := by
  intro x lhs
  have: x ∈ cone S := by
    simp [trunc_cone] at lhs
    exact lhs.left
  exact (cone_lemma S x).mp this


lemma disj_lemma (n : ℕ) (fam : Fin n → S2_sub)
  (disj : ∀ (i j : Fin n), i ≠ j → Disjoint (fam i).val (fam j).val) :
∀ (i j : Fin n), i ≠ j → Disjoint (trunc_cone (fam i)) (trunc_cone (fam j)) := by
    intro i j inej
    apply Set.disjoint_iff.mpr
    intro x ⟨xini, xinj⟩
    simp
    have badi: normed x ∈ (fam i).val := by
      exact (trunc_cone_lemma ( fam i) x) xini
    have badj: normed x ∈ (fam j).val := by
      exact (trunc_cone_lemma ( fam j) x) xinj
    exact (Set.disjoint_iff.mp (disj i j inej)) ⟨badi, badj⟩

lemma cover_lemma (n : ℕ) (fam : Fin n → S2_sub) (T : S2_sub)
  (cover : (⋃ i, (fam i).val) = T.val) : (⋃ i, trunc_cone (fam i)) = trunc_cone T := by
  ext x
  constructor
  · intro xincones
    simp at xincones
    obtain ⟨i, pi⟩ := xincones
    have lem : normed x ∈ (fam i).val := (trunc_cone_lemma (fam i) x) pi
    by_contra xnitct
    have small:  ‖x‖ ≤ 1 := by
      simp [trunc_cone] at pi
      simp [B3] at pi
      exact pi.right
    have noteven:  x ∉ cone T := by
      by_contra xincone
      have inb3: x∈ B3 := by simp [B3]; exact small
      exact xnitct ⟨xincone, inb3⟩
    have bad: (normed x) ∉ T.val := by
      by_contra nx_in_tval
      exact noteven ((cone_lemma T x).mpr nx_in_tval)
    rw [←cover] at bad
    rw [Set.mem_iUnion] at bad
    simp at bad
    exact (bad i) lem
  · intro xincone
    simp [trunc_cone] at xincone
    have intval: normed x ∈ T.val := (trunc_cone_lemma T x) xincone
    rw [←cover] at intval; simp at intval
    obtain ⟨i, pi⟩ := intval
    have piece : x ∈ cone (fam i) := by exact (cone_lemma (fam i) x).mpr pi
    have piece_t: x ∈ trunc_cone (fam i) := ⟨piece, xincone.right⟩
    simp
    use i


instance : SMulCommClass ℝ (↥SO3) R3 where
  smul_comm:  ∀ (k : ℝ) (g : SO3) (v : R3), k • g • v = g • k • v := by
    intro k g v
    calc k • g • v
    _ = k • (WithLp.toLp 2 (Matrix.mulVec g v)) := by rfl
    _ = (WithLp.toLp 2 (k • Matrix.mulVec g v)) := by simp
    _ = (WithLp.toLp 2 (Matrix.mulVec g (k • v))) :=  by
      rw [(Matrix.mulVec_smul g.val k v).symm]; rfl
    _ = g • k • v := by rfl



lemma map_lemma (n : ℕ) (map : Fin n -> SO3) (famA : Fin n → S2_sub) (famB : Fin n → S2_sub)
  (map_prop : ∀ (i : Fin n), f (map i)'' (famA i).val = (famB i).val) :
∀ (i: Fin n), f (map i) '' trunc_cone (famA i) = trunc_cone (famB i)  := by
  intro i
  have tops:_ :=map_prop i

  ext x
  constructor
  · intro xinmi
    simp [trunc_cone]
    simp [cone]
    simp [trunc_cone] at xinmi
    simp [cone] at xinmi
    obtain ⟨s, v, psv⟩ := xinmi
    constructor
    · use s
      use f (map i) v
      constructor
      · simp [f]
        simp [f] at psv
        rw [smul_comm]
        exact psv.right.symm
      · constructor
        · rw [←tops]
          apply (Set.mem_image (f (map i)) (famA i).val (f (map i) v)).mpr
          use v
          constructor
          · exact psv.left.left.left
          · rfl
        · exact psv.left.left.right
    · simp [B3]
      rw [←psv.right]
      simp [f]
      rw [so3_fixes_norm]
      simp [B3] at psv
      exact psv.left.right
  · intro xinpiece
    simp [trunc_cone, cone]
    simp [trunc_cone, cone] at xinpiece
    obtain ⟨s, w, psw ⟩ := xinpiece.left
    use s
    use f (map i)⁻¹ w
    simp [f]
    constructor
    · constructor
      · constructor
        · rw [←tops] at psw
          have this: w ∈ f (map i) '' (famA i).val := psw.right.left
          exact Set.mem_smul_set_iff_inv_smul_mem.mp this
        · exact psw.right.right
      · have cm:  s • (map i)⁻¹ • w = (map i)⁻¹ • s • w := smul_comm s (map i)⁻¹ w
        rw [cm]
        simp [B3]
        rw [so3_fixes_norm ((map i)⁻¹) (s • w)]
        rw [←psw.left]
        simp [B3] at xinpiece
        exact xinpiece.right
    · rw [smul_comm s]
      simp
      exact psw.left.symm


---
-- Section Goal:
-- define the family of rotation `skew_rot` and some basic propertis

def x_axis_vec : R3 := to_R3 ![1, 0, 0]
lemma x_axis_on_sphere : x_axis_vec ∈ S2 := by
  simp [S2, x_axis_vec, to_R3]
  simp [norm]
  simp [Fin.sum_univ_three]
def x_axis : S2 := ⟨x_axis_vec, x_axis_on_sphere⟩


-- This should be rotation around a line through (0,0,.5) in the x z plane parallel to the x-axis.
noncomputable def skew_rot (θ : ℝ) : G3 :=
  let offset : R3 := to_R3 ![0, 0, 0.5]
  let shift (p : R3) : R3 := p + offset
  let unshift (p : R3) : R3 := p - offset


  {
    toFun := shift ∘ (rot_iso x_axis θ) ∘ unshift
    invFun := shift ∘ (rot_iso x_axis (-θ)) ∘ unshift
    left_inv := by
      intro x
      simp
      simp [shift, unshift]
      rw [rot_iso_comp]
      rw [rot_iso_comp]
      simp
      rw [triv_rot_iso]
      simp


    right_inv := by
      intro x
      simp
      simp [shift, unshift]
      repeat  rw [rot_iso_comp]
      simp
      rw [triv_rot_iso]
      simp


    isometry_toFun := by
      rw [Isometry]
      intro x1 x2
      rw [Isometry.comp]
      · simp [shift]
        exact isometry_add_right offset
      · intro x1 x2
        rw [Isometry.comp]
        · simp [Isometry]
        · simp [unshift]
          change Isometry (fun p ↦ p + -offset)
          exact isometry_add_right (-offset)

  }

lemma f_triv_g3 : (f (skew_rot r)) = skew_rot r := rfl


lemma skew_rot_comp_add (t1 t2 : ℝ) : (skew_rot t1) ∘ (skew_rot t2) = skew_rot (t1 + t2) := by
  simp [skew_rot]
  ext x ind
  simp
  rw [←rot_iso_comp_add x_axis t1 t2]
  simp

lemma skew_rot_power_lemma (r : ℝ) : ((skew_rot r))^[n] = (skew_rot (n*r)) := by
  induction n with
  | zero =>
    simp
    simp [skew_rot]
    rw [triv_rot_iso x_axis]
    simp [to_R3]
    ext x i
    fin_cases i
    <;> simp
  | succ k ih =>
    rw [Function.iterate_succ']
    rw [ih]
    rw [skew_rot_comp_add]
    apply congrArg
    apply congrArg
    simp [Nat.cast_add]
    linarith

lemma origin_cont (T : ℝ) : ‖(skew_rot T) origin‖ ≤ 1 := by

  have half_lem : ‖ to_R3 ![0, 0, 0.5]‖ ≤ (0.5 : ℝ) := by
    simp [norm]
    simp [to_R3]
    simp [Fin.sum_univ_three]
    norm_num

  have i1: ‖rot_iso (x_axis) T  (origin - to_R3 ![0, 0, 0.5])‖ ≤ (0.5 : ℝ) := by
    have norm_pres: ‖(rot_iso (x_axis) T) (origin - to_R3 ![0, 0, 0.5])‖ =
      ‖origin - to_R3 ![0, 0, 0.5]‖ := by rw [(rot_iso (x_axis) T).norm_map ]
    rw [norm_pres]
    simp [origin, to_R3]
    exact half_lem

  calc
    ‖(skew_rot T) origin‖ = ‖((rot_iso x_axis T)  (origin - to_R3 ![0, 0, 0.5]))
      + to_R3 ![0, 0, 0.5]‖ := by simp [skew_rot];
    _ ≤ ‖(rot_iso x_axis T) (origin - to_R3 ![0, 0, 0.5])‖ + ‖to_R3 ![0, 0, 0.5]‖ := by
      apply norm_add_le
    _ ≤ (0.5 : ℝ) + (0.5 : ℝ) := by linarith [i1, half_lem]
    _ = (1 : ℝ) := by norm_num


lemma srot_containment : ∀r : ℝ, orbit (skew_rot r) {origin} ⊆ B3 := by
  intro r
  simp only [orbit]
  simp only [B3]
  intro p pinunion
  simp  at pinunion
  obtain ⟨n, pn ⟩ := pinunion
  rw [f_triv_g3] at pn
  rw [skew_rot_power_lemma] at pn
  set T := n * r with Ndef
  rw [←pn]
  simp
  exact origin_cont T


def origin_in_s : ({origin} : Set R3) := ⟨origin, (by simp)⟩

lemma BadAtN_skew_rot :
  (BadAtN skew_rot {origin} origin_in_s origin_in_s n) =
      {θ : ℝ | ∃k : ℤ, ((n + 1 : ℝ) * θ) / (2 * Real.pi) = k} := by
      simp [BadAtN]
      simp [origin_in_s]
      ext θ
      simp
      rw [←Function.iterate_succ_apply (f (skew_rot θ)) n origin]
      rw [f_triv_g3]
      rw [skew_rot_power_lemma]
      simp [skew_rot]
      constructor
      · intro lhs
        apply congrArg (fun x ↦ x - to_R3 ![0, 0, 0.5]) at lhs
        simp at lhs
        rw [←map_sub (rot_iso x_axis ((↑n + 1) * θ))] at lhs

        have nzv : ((operp x_axis (origin - to_R3 ![0, 0, 0.5])) ≠ 0) := by
          rw [operp, origin]
          simp
          simp [orth]
          simp [to_R3]
          simp [x_axis, x_axis_vec]
          by_contra inspan
          obtain ⟨a, pa⟩ := Submodule.mem_span_singleton.mp inspan
          simp [to_R3] at pa
          norm_num at pa
          have h0 := congrArg (fun v => v 2) pa
          simp at h0

        have :_ := (rot_iso_fixed x_axis (origin -(to_R3 ![0, 0, 0.5]))) ⟨nzv, lhs⟩
        obtain ⟨k, pk⟩ := this
        use k
        rw [pk]
        field_simp
      · intro lhs
        have asgood: (rot_iso x_axis ((↑n + 1) * θ)) (origin - to_R3 ![0, 0, 0.5])  =
          origin - to_R3 ![0, 0, 0.5] := by
          obtain ⟨k, pk⟩ := lhs
          field_simp at pk
          rw [pk]
          exact rot_iso_fixed_back x_axis (origin - to_R3 ![0, 0, 0.5]) k

        apply congrArg (fun x ↦ x + to_R3 ![0, 0, 0.5]) at asgood
        simp at asgood
        exact asgood


lemma BadAtN_skew_rot_countable :
  Set.Countable (BadAtN skew_rot {origin} origin_in_s origin_in_s n) := by
    rw [BadAtN_skew_rot]
    let foo (k : ℤ) := (k : ℝ) * (2 * Real.pi) / (n + 1 : ℝ)
    have imlem : {θ | ∃ k : ℤ, (↑n + 1) * θ / (2 * Real.pi) = ↑k} = foo '' (Set.univ : Set ℤ) := by
      ext t
      simp
      simp [foo]
      field_simp
      tauto
    rw [imlem]
    apply Set.Countable.image
    exact Set.countable_univ




lemma bad_as_union_skew_rot :
  Bad skew_rot ({origin}) = ⋃ n : ℕ, BadAtN (skew_rot) {origin} origin_in_s origin_in_s n  := by
  rw [bad_as_union]
  simp [BadAt]
  simp [origin_in_s]


lemma countable_bad_skew_rot : Countable (Bad skew_rot {origin}) := by
  rw [bad_as_union_skew_rot]
  apply Set.countable_iUnion
  intro n
  exact BadAtN_skew_rot_countable
end TilleyBT

-- Adapted from BanachTarski/Basic.lean.
namespace TilleyBT
/-- In this top-level module  we prove the main theorems specific
    Equidecompsibility and Paridoxicality.
    In particular we prove the main theorem that
    theorem banach_tarski_paradox_B3 : Paradoxical G3 B3 -/


def Equidecomposible {X : Type*} (G : Type*) [Group G] [MulAction G X] (E F : Set X) : Prop :=
  ∃ n : Nat,
  ∃ As : Fin n → Set X,
  ∃ Bs : Fin n → Set X,
  (∀ i j : Fin n, (i ≠ j) → Disjoint (As i) (As j)) ∧
  (∀ i j : Fin n, (i ≠ j) → Disjoint (Bs i) (Bs j)) ∧
  (⋃ i : Fin n, (As i)) = E ∧
  (⋃ i : Fin n, (Bs i)) = F ∧
  ∃ g : Fin n → G,
  (∀ i : Fin n, ((fun (x : X) ↦ (g i) • x) '' (As i)) = Bs i)

/-- Equidecomposibility is a transitive relation. -/
lemma equidecomposibility_trans
    {X : Type*} {G : Type*} [Group G] [MulAction G X] :
    ∀ {L M N : Set X}, Equidecomposible G L M →
    Equidecomposible G M N → Equidecomposible G L N := by

  intro L M N equiLM equiMN
  obtain ⟨nLM, ALs, BMs, pdAL, pdBM, coverAL, coverBM, gLM, pmapLM⟩ := equiLM
  obtain ⟨nMN, AMs, BNs, pdAM, pdBN, coverAM, coverBN, gMN, pmapMN⟩ := equiMN


  let n := nLM * nMN
  let A (i : Fin nLM) (j : Fin nMN) := (ALs i) ∩ (f ((gLM i)⁻¹) '' AMs j)
  let B (i : Fin nLM) (j : Fin nMN) := (f (gMN j) '' (BMs i)) ∩ BNs j

  -- Todo:  I absolutely hate this way of inferring the divisor/modulus from
  -- fintype.  See if there is a better practice.
  let As (k : Fin n) := A (k.divNat) (k.modNat)
  let Bs (k : Fin n) := B (k.divNat) (k.modNat)

  have pdA: (∀ i j : Fin n, (i ≠ j) → Disjoint (As i) (As j))  := by
    intro i j inej
    apply Set.disjoint_iff.mpr
    intro bad ⟨pbadi, pbadj⟩
    simp
    simp [As, A] at pbadi
    simp [As, A] at pbadj
    obtain (diff_div | diff_mod) :_ := ml inej
    --case 1
    · have djaldiv : _ := pdAL i.divNat j.divNat diff_div
      have notgood :_ := Set.disjoint_iff.mp  djaldiv
      exact notgood ⟨pbadi.left, pbadj.left⟩
    --case 2
    · obtain ⟨pre_i, p_pre_i⟩ := pbadi.right
      obtain ⟨pre_j, p_pre_j⟩ := pbadj.right
      rw [←diff_mod.left] at p_pre_j

      let g := @f X G _ _ ((gLM i.divNat)⁻¹)

      have equal_images : g pre_i = g pre_j := calc g pre_i
        _ = bad :=  p_pre_i.right
        _ = g pre_j := p_pre_j.right.symm

      have equal_preimages: pre_i = pre_j := smul_left_cancel (gLM i.divNat)⁻¹ equal_images
      rw [←equal_preimages] at p_pre_j

      have djammod: _ := pdAM i.modNat j.modNat diff_mod.right
      have notgood :_ := Set.disjoint_iff.mp djammod
      exact notgood ⟨p_pre_i.left, p_pre_j.left⟩

  have pdB: (∀ i j : Fin n, (i ≠ j) → Disjoint (Bs i) (Bs j))  := by
    intro i j inej
    apply Set.disjoint_iff.mpr
    intro bad ⟨pbadi, pbadj⟩
    simp
    simp [Bs, B] at pbadi
    simp [Bs, B] at pbadj
    obtain (diff_mod | diff_div) :_ := ml2 inej
    --case 1
    · have djbndiv:_:= pdBN i.modNat j.modNat diff_mod
      have notgood: _:= Set.disjoint_iff.mp djbndiv
      exact notgood ⟨pbadi.right, pbadj.right⟩
    --case 2
    · rw [←diff_div.left] at pbadj
      obtain ⟨pre_i, p_pre_i⟩ := pbadi.left
      obtain ⟨pre_j, p_pre_j⟩ := pbadj.left
      let g := @f X G _ _ (gMN i.modNat)
      have equal_images : g pre_i = g pre_j := calc g pre_i
        _ = bad :=  p_pre_i.right
        _ = g pre_j := p_pre_j.right.symm
      have equal_preimages: pre_i = pre_j := smul_left_cancel (gMN i.modNat) equal_images
      rw [← equal_preimages] at p_pre_j
      have djbmdiv :_ := pdBM i.divNat j.divNat diff_div.right
      have notgood: _:= Set.disjoint_iff.mp djbmdiv
      exact notgood ⟨p_pre_i.left, p_pre_j.left⟩

  have coverA : (⋃ i : Fin n, (As i)) = L := by
    simp [As, A]
    ext x
    constructor

    -- LTR
    · intro inunion
      simp [Set.mem_iUnion] at inunion
      obtain ⟨j, pj⟩ := inunion
      have inas : x ∈ ⋃ i, ALs i  := by
        simp
        exact ⟨j.divNat, pj.left⟩
      rw [coverAL] at inas
      exact inas

    -- RTL

    intro xinL
    rw [←coverAL] at xinL

    obtain ⟨S, pi⟩ := xinL
    simp at pi
    obtain ⟨y, py⟩ := pi.left
    let mem := pi.right
    rw [←py] at mem

    let z:= f (gLM y) x

    have pr: z ∈ f (gLM y) '' (ALs y) := by
      simp
      use x

    change z ∈ (fun x => gLM y • x) '' ALs y at pr
    rw [pmapLM y] at pr
    have zinun : z ∈ ⋃ i, BMs i := by
      simp
      exact ⟨y, pr⟩
    have zinM: z ∈ M := by rwa [coverBM] at zinun
    rw [←coverAM] at zinM
    obtain ⟨T, pT⟩ := zinM
    simp at pT
    obtain ⟨w, pw⟩ := pT.left
    let mem2 := pT.right
    rw [←pw] at mem2

    have rhs: x ∈ f (gLM y)⁻¹ '' AMs w := by
      simp
      use z
      simp [z]
      simp [f]
      simp [z] at mem2
      simp [f] at mem2
      exact mem2

    let d :Fin n := finProdFinEquiv.toFun (y, w)
    have invres: (y, w) = finProdFinEquiv.invFun d := by simp [d]
    have invres2: (y, w) = (d.divNat, d.modNat) := by simp [invres]
    injection invres2.symm with dy dw
    rw [Set.mem_iUnion]
    use d
    simp only [dy, dw]
    exact ⟨mem, rhs⟩

  have coverB : (⋃ i : Fin n, (Bs i)) = N := by
    simp [Bs, B]
    ext x
    constructor
    --LTR
    · intro inunion
      simp [Set.mem_iUnion] at inunion
      obtain ⟨j, pj⟩ := inunion
      have inbs : x ∈ ⋃ i, BNs i  := by
        simp
        exact ⟨j.modNat, pj.right⟩
      rw [coverBN] at inbs
      exact inbs
    --RTL
    intro xinN
    rw [←coverBN] at xinN
    simp at xinN
    obtain ⟨m, pm⟩ := xinN
    let rhs := pm
    rw [←pmapMN m] at pm

    simp at pm
    obtain ⟨pre_x, p_pre_x⟩ := pm
    have prexinM: pre_x∈ M := by
      rw [←coverAM]
      simp
      exact ⟨m, p_pre_x.left⟩

    rw [←coverBM] at prexinM
    simp at prexinM
    obtain ⟨d, pd⟩ := prexinM
    have lhs: x ∈ f (gMN m) '' BMs d := by
      simp
      use pre_x
      simp [f]
      exact ⟨pd, p_pre_x.right⟩
    simp only [Set.mem_iUnion]

    let a :Fin n := finProdFinEquiv.toFun (d, m)
    have invres: (d, m) = finProdFinEquiv.invFun a := by simp [a]
    have invres2: (d, m) = (a.divNat, a.modNat) := by simp [invres]
    injection invres2.symm with dy dw
    use a
    rw [dy, dw]
    exact ⟨lhs, rhs⟩


  let g : Fin n → G := fun k ↦ (gMN k.modNat) * (gLM k.divNat)
  let pmap_LN :   (∀ i : Fin n, ((fun (x : X) ↦ (g i) • x) '' (As i)) = Bs i) := by
    intro i
    simp [g]
    simp [As, Bs]
    dsimp [A, B]
    have star_elim:_:= @fcomp X _ _ _ (gMN i.modNat) (gLM i.divNat)
    rw [star_elim]

    let comp : X → X := ((fun x ↦ gMN i.modNat • x) ∘ (fun x ↦ gLM i.divNat • x))
    let s:= ALs i.divNat
    let t:= f (gLM i.divNat)⁻¹ '' AMs i.modNat
    have comp_injective : Function.Injective comp := by
      intro x y cxeqcy
      simp [comp]at cxeqcy
      exact cxeqcy

    have lem2: comp '' (s ∩ t) = (comp '' s) ∩ (comp '' t) := Set.image_inter comp_injective
    simp only [s, t, comp, f] at lem2
    dsimp at lem2
    simp [f]
    rw [lem2]
    -- Simp keeps collapsing compositions
    have annoying1 : (fun a : X ↦ (gMN i.modNat) • (gLM i.divNat) • a) = comp := by rfl

    rw [annoying1]
    rw [Set.image_comp]

    have lem3:_ := pmapLM i.divNat
    rw [lem3]
    have rest :  ((fun a ↦ gMN i.modNat • a) ∘ fun a ↦ gLM i.divNat • a) ''
    ((fun a ↦ (gLM i.divNat)⁻¹ • a) '' AMs i.modNat) = BNs i.modNat := by
      rw [Set.image_comp]
      rw [← Set.image_comp (fun a ↦ gLM i.divNat • a)]
      simp
      exact pmapMN i.modNat

    exact congrArg (fun Z => (f (gMN i.modNat) '' BMs i.divNat) ∩ Z) rest


  exact  ⟨n, As, Bs, pdA, pdB, coverA, coverB, g, pmap_LN⟩



/-- Equidecomposibility is a symmetric relation. -/
lemma equidecomposibility_symm {X : Type*} {G : Type*} [Group G] [MulAction G X] :
∀ {M N : Set X}, Equidecomposible G M N → Equidecomposible G N M := by
  rintro M N ⟨n, As, Bs, pdAs, pdBs, coverAs, coverBs, g, pmap⟩

  let g_inv := fun (k : Fin n) ↦ (g k)⁻¹
  let pmap_inv :   (∀ i : Fin n, ((fun (x : X) ↦ (g i)⁻¹ • x) '' (Bs i)) = As i) := by
    intro i
    rw [←pmap i]
    rw [←Set.image_comp]
    simp

  exact ⟨n, Bs, As, pdBs, pdAs, coverBs, coverAs, g_inv, pmap_inv⟩


def Paradoxical {X : Type*} (G : Type*) [Group G] [MulAction G X] (E : Set X) : Prop :=
  Set.Nonempty E ∧
  ∃ C D :  Set X,
  (C ⊆ E) ∧ (D ⊆ E) ∧ (Disjoint C D) ∧
  (Equidecomposible G C E) ∧ (Equidecomposible G D E)

/-- Equidecomposibility preserves Paradoxicallity. -/
lemma paradoxical_of_equidecomposible_of_paradoxical
  {X : Type*} (G : Type*) [Group G] [MulAction G X] (E F : Set X) :
Paradoxical G E → Equidecomposible G E F → Paradoxical G F := by
  intro paraE equiEF
  obtain ⟨neE, C, D, csube, dsube, disjcd, equiCE, equiDE⟩ := paraE
  let ⟨n, As, Bs, pdAs, pdBs, coverAs, coverBs, g, pmap⟩ := equiEF

  constructor
  -- Nonempty F
  · obtain ⟨e, pe⟩ := neE
    obtain ⟨ie, pie⟩ := by
      rw [←coverAs] at pe
      rwa [Set.mem_iUnion] at pe
    have inter:_ := pmap ie
    have inter2: (g ie • e) ∈ (fun x ↦ g ie • x) '' As ie := by
      simp [pie]
    let f:= g ie • e

    have inter3: f ∈ Bs ie := by rwa [inter] at inter2

    have inter4: f ∈ F := by
      rw [←coverBs, Set.mem_iUnion]
      exact ⟨ie, inter3⟩
    exact ⟨f, inter4⟩

  -- ∃ C D, C ⊆ F ∧ D ⊆ F ∧ ...
  let gC := ⋃ i, (fun (x : X) ↦ (g i) • x) '' (C ∩ (As i))
  let gD := ⋃ i, (fun (x : X) ↦ (g i) • x) '' (D ∩ (As i))
  use gC, gD

  -- gC ⊆ F ∧ gD ⊆ F ∧ Disjoint gC gD ∧
  --   Equidecomposible G gC F ∧ Equidecomposible G gD F
  constructor
  -- gC ⊆ F
  · intro gc gc_in_gC
    rw [← coverBs, Set.mem_iUnion]
    dsimp [gC] at gc_in_gC
    simp only [Set.mem_iUnion] at gc_in_gC
    obtain ⟨i, ⟨x, px⟩⟩ := gc_in_gC
    simp at px
    have inter0: gc ∈ ((fun x ↦ (g i) • x) '' (As i)) := by
      simp
      tauto
    rw [pmap i] at inter0
    exact ⟨i, inter0⟩

  constructor
  -- gD ⊆ F
  · intro gd gd_in_gD
    rw [← coverBs, Set.mem_iUnion]
    dsimp [gD] at gd_in_gD
    simp only [Set.mem_iUnion] at gd_in_gD
    obtain ⟨i, ⟨x, px⟩⟩ := gd_in_gD
    simp at px
    have inter0: gd ∈ ((fun x ↦ (g i) • x) '' (As i)) := by
      simp
      tauto
    rw [pmap i] at inter0
    exact ⟨i, inter0⟩

  constructor
  -- Disjoint gC gD
  · apply Set.disjoint_iff.mpr
    intro y ⟨y_in_gC, y_in_gD⟩
    simp [gC] at y_in_gC
    simp [gD] at y_in_gD
    let ⟨i_c, c, pc⟩ := y_in_gC
    let ⟨i_d, d, pd⟩ := y_in_gD
    have bc :_ := pmap i_c
    have bd :_ := pmap i_d
    have jc : y ∈ (fun x ↦ g i_c • x) '' As i_c  := by
      simp
      tauto
    have jd : y ∈ (fun x ↦ g i_d • x) '' As i_d  := by
      simp
      tauto
    have cB : y ∈ Bs i_c := by rw [pmap i_c] at jc; exact jc
    have dB : y ∈ Bs i_d := by rw [pmap i_d] at jd; exact jd
    have notBdis: ¬ Disjoint (Bs i_c) (Bs i_d) := Set.not_disjoint_iff.mpr ⟨y, cB, dB⟩
    have iceqid: i_c = i_d := by
      by_contra p
      apply mt (pdBs i_c i_d) notBdis p
    rw [←iceqid] at pd
    let h := g i_c
    have hceqhd: h • c = h • d := Eq.trans pc.right pd.right.symm
    -- There must be a theorem for this
    have c_eq_d: _ := calc c
      _ = h⁻¹ • (h • c) := (inv_smul_smul h c).symm
      _ = h⁻¹ • (h • d) := by rw [hceqhd]
      _ = d := inv_smul_smul h d
    rw [←c_eq_d] at pd
    have cinCD : c ∈ C ∩ D := ⟨pc.left.left, pd.left.left⟩
    apply (Set.disjoint_iff.mp disjcd) cinCD

  constructor

  -- let gC := ⋃ i, (fun (x : X) ↦ (g i) • x) '' (C ∩ (As i))
  -- Equidecomposible G gC F
  -- We go gC to C, C to E, E to F
  · let ACs := fun i ↦ C ∩ (As i)
    let BGCs := fun i ↦ gC ∩ (Bs i)
    have pdACs :  (∀ i j : Fin n, (i ≠ j) → Disjoint (ACs i) (ACs j))  := by
      intro i j inej
      apply Set.disjoint_iff.mpr
      simp [ACs]
      have lem:_:= pdAs i j inej
      apply Set.disjoint_iff.mp at lem
      simp at lem
      ext x
      constructor
      · intro lhs
        have bad: x ∈ As i ∩ As j := ⟨lhs.left.right, lhs.right.right⟩
        rw [lem] at bad
        exact bad
      · simp

    have pdBGCs :  (∀ i j : Fin n, (i ≠ j) → Disjoint (BGCs i) (BGCs j))  := by
      intro i j inej
      apply Set.disjoint_iff.mpr
      simp [BGCs]
      have lem:_:= pdBs i j inej
      apply Set.disjoint_iff.mp at lem
      simp at lem
      ext x
      constructor
      · intro lhs
        have bad : x ∈ Bs i ∩ Bs j := ⟨lhs.left.right, lhs.right.right⟩
        rw [lem] at bad
        exact bad
      · simp

    have coverACs : (⋃ i : Fin n, (ACs i)) = C := by
      simp [ACs]
      exact calc ⋃ i, C ∩ As i
      _ = C ∩ (⋃ i, As i) := by rw [Set.inter_iUnion C As]
      _ = C ∩ E := by rw [←coverAs]
      _ = C := by apply Set.inter_eq_left.mpr; exact csube

    have coverBGCs : (⋃ i : Fin n, (BGCs i)) = gC := by
      simp [BGCs]

      have gcsubf: gC ⊆ F := by
        intro x xingc
        simp [gC] at xingc
        obtain ⟨ind, px, pind⟩ := xingc

        have mem : x ∈ f (g ind) '' (As ind) := by
          simp
          use px
          simp [f]
          simp [pind]

        change x ∈ (fun y => g ind • y) '' As ind at mem
        rw [pmap ind] at mem
        rw [←coverBs]
        simp
        exact ⟨ind, mem⟩

      exact calc ⋃ i, gC ∩ Bs i
      _ = gC ∩ (⋃ i, Bs i) := by rw [Set.inter_iUnion gC Bs]
      _ = gC ∩ F := by rw [←coverBs]
      _ = gC := by apply Set.inter_eq_left.mpr; exact gcsubf

    have pmap_restrict_c : (∀ i : Fin n, ((fun (x : X) ↦ (g i) • x) '' (ACs i)) = BGCs i) := by
      intro k
      simp [ACs, BGCs]
      have gkinj : Function.Injective (fun a ↦ (g k) • a : X → X) := by
        intro a b eq
        simp at eq
        exact eq

      rw [Set.image_inter gkinj]
      rw [pmap k]
      simp [gC]
      ext x
      constructor
      · intro lhs
        constructor
        · simp only [Set.mem_iUnion]
          use k
          rw [Set.image_inter gkinj]
          rw [pmap k]
          exact lhs
        · exact lhs.right
      · intro cond2
        have bigu := cond2.left
        simp only [Set.mem_iUnion] at bigu
        obtain ⟨i, pi⟩ := bigu
        have iisk : i = k := by
          by_contra bad
          have xinbsi: x ∈ (Bs i) := by
            rw [←pmap i]
            simp
            simp at pi
            tauto
          have disjBs :_:= pdBs i k bad
          have badbad: x ∈ Bs i ∩ Bs k := ⟨xinbsi, cond2.right⟩
          have sobad : _ := Set.disjoint_iff.mp disjBs
          exact sobad badbad
        rw [iisk] at pi
        rw [Set.image_inter gkinj] at pi
        rw [←pmap k]
        exact pi


    have equiCgC: Equidecomposible G C gC :=
      ⟨n, ACs, BGCs, pdACs, pdBGCs, coverACs, coverBGCs, g, pmap_restrict_c⟩

    have equiCF: Equidecomposible G C F := equidecomposibility_trans equiCE equiEF
    have equigCC : Equidecomposible G gC C := equidecomposibility_symm equiCgC
    exact equidecomposibility_trans  equigCC equiCF

  -- let gD := ⋃ i, (fun (x : X) ↦ (g i) • x) '' (D ∩ (As i))
  -- Equidecomposible G gD F
  -- We go gD to D, D to E, E to F
  let ADs := fun i ↦ D ∩ (As i)
  let BGDs := fun i ↦ gD ∩ (Bs i)
  have pdADs :  (∀ i j : Fin n, (i ≠ j) → Disjoint (ADs i) (ADs j))  := by
    intro i j inej
    apply Set.disjoint_iff.mpr
    simp [ADs]
    have lem:_:= pdAs i j inej
    apply Set.disjoint_iff.mp at lem
    simp at lem
    ext x
    constructor
    · intro lhs
      have bad: x ∈ As i ∩ As j := ⟨lhs.left.right, lhs.right.right⟩
      rw [lem] at bad
      exact bad
    · simp

  have pdBGDs :  (∀ i j : Fin n, (i ≠ j) → Disjoint (BGDs i) (BGDs j))  := by
    intro i j inej
    apply Set.disjoint_iff.mpr
    simp [BGDs]
    have lem:_:= pdBs i j inej
    apply Set.disjoint_iff.mp at lem
    simp at lem
    ext x
    constructor
    · intro lhs
      have bad : x ∈ Bs i ∩ Bs j := ⟨lhs.left.right, lhs.right.right⟩
      rw [lem] at bad
      exact bad
    · simp


  have coverADs : (⋃ i : Fin n, (ADs i)) = D := by
    simp [ADs]
    exact calc ⋃ i, D ∩ As i
    _ = D ∩ (⋃ i, As i) := by rw [Set.inter_iUnion D As]
    _ = D ∩ E := by rw [←coverAs]
    _ = D := by apply Set.inter_eq_left.mpr; exact dsube

  have coverBGDs : (⋃ i : Fin n, (BGDs i)) = gD := by
    simp [BGDs]

    have gcsubf: gD ⊆ F := by
      intro x xingc
      simp [gD] at xingc
      obtain ⟨ind, px, pind⟩ := xingc

      have mem : x ∈ f (g ind) '' (As ind) := by
        simp
        use px
        simp [f]
        simp [pind]

      change x ∈ (fun y => g ind • y) '' As ind at mem
      rw [pmap ind] at mem
      rw [←coverBs]
      simp
      exact ⟨ind, mem⟩

    exact calc ⋃ i, gD ∩ Bs i
    _ = gD ∩ (⋃ i, Bs i) := by rw [Set.inter_iUnion gD Bs]
    _ = gD ∩ F := by rw [←coverBs]
    _ = gD := by apply Set.inter_eq_left.mpr; exact gcsubf


  have pmap_restrict_d : (∀ i : Fin n, ((fun (x : X) ↦ (g i) • x) '' (ADs i)) = BGDs i) := by
    intro k
    simp [ADs, BGDs]
    have gkinj : Function.Injective (fun a ↦ (g k) • a : X → X) := finj (g k)
    rw [Set.image_inter gkinj]
    rw [pmap k]
    simp [gD]
    ext x
    constructor
    · intro lhs
      constructor
      · simp only [Set.mem_iUnion]
        use k
        rw [Set.image_inter gkinj]
        rw [pmap k]
        exact lhs
      · exact lhs.right
    intro cond2
    have bigu := cond2.left
    simp only [Set.mem_iUnion] at bigu
    obtain ⟨i, pi⟩ := bigu
    have iisk : i = k := by
      by_contra bad
      have xinbsi: x ∈ (Bs i) := by
        rw [←pmap i]
        simp
        simp at pi
        tauto
      have disjBs :_:= pdBs i k bad
      have badbad: x ∈ Bs i ∩ Bs k := ⟨xinbsi, cond2.right⟩
      have sobad : _ := Set.disjoint_iff.mp disjBs
      exact sobad badbad
    rw [iisk] at pi
    rw [Set.image_inter gkinj] at pi
    rw [←pmap k]
    exact pi


  have equiDgD: Equidecomposible G D gD :=
    ⟨n, ADs, BGDs, pdADs, pdBGDs, coverADs, coverBGDs, g, pmap_restrict_d⟩

  have equiDF: Equidecomposible G D F := equidecomposibility_trans equiDE equiEF
  have  equigDD: Equidecomposible G gD D := equidecomposibility_symm equiDgD
  exact equidecomposibility_trans equigDD equiDF

lemma equidecomposible_of_supergroup_of_equidecomposible
    {X : Type*} (G : Type*) [Group G] [MulAction G X] (E F : Set X) :
∀ H : Subgroup G, (Equidecomposible H E F → Equidecomposible G E F) := by
  intro H
  rintro ⟨n, As, Bs, pdA, pdB, coverA, coverB, g, pmap⟩
  let g_cast := fun n ↦ ((g n) : G)
  exact ⟨n, As, Bs, pdA, pdB, coverA, coverB, g_cast, pmap⟩


lemma paradoxical_of_supergroup_of_paradoxical
    {X : Type*} (G : Type*) [Group G] [MulAction G X] (H : Subgroup G) (E : Set X) :
Paradoxical H E → Paradoxical G E := by
  rintro ⟨neE, C, D, csube, dsube, disjcd, equiHCE, equiHDE⟩
  have equiGCE: Equidecomposible G C E :=
    equidecomposible_of_supergroup_of_equidecomposible G C E H equiHCE
  have equiGDE: Equidecomposible G D E :=
    equidecomposible_of_supergroup_of_equidecomposible G D E H equiHDE
  exact ⟨neE, C, D, csube, dsube, disjcd, equiGCE, equiGDE⟩


def SelfParadoxical (G : Type*) [Group G] : Prop := Paradoxical G (Set.univ : Set G)

theorem paradoxical_preserved_by_iso
    {X Y : Type*} {G H : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (E : Set X) (iso : G ≃* H) (f : X ≃ Y) :
    (∀ x : X, ∀ g : G, (iso g) • (f x) = f (g • x)) →
    Paradoxical G E → Paradoxical H (f '' E) := by

  intro good_behavior
  rintro ⟨neE, C, D, csube, dsube, disjcd, equiGCE, equiGDE⟩

  let imE := f '' E
  have neimE : Set.Nonempty imE := by
    apply Set.Nonempty.image
    exact neE

  let imC := f '' C
  let imD := f '' D
  let imcsubime: imC ⊆ imE :=  by
    --oddly while there is Set.image_subset_image_iff, there
    -- is no one-directional version (that does not require Injectiveness)
    apply Set.image_subset_iff.mpr
    intro c cinC
    have this:_ := csube cinC
    simp
    simp [imE]
    exact this

  let imdsubime: imD ⊆ imE :=  by
    apply Set.image_subset_iff.mpr
    intro d dinD
    have this:_ := dsube dinD
    simp
    simp [imE]
    exact this

  let disjimcimd : Disjoint imC imD := by
    let inj : (Function.Injective f) := Equiv.injective f
    apply (Set.disjoint_image_iff inj).mpr
    exact disjcd


  obtain ⟨n, CAs, CBs, pdCA, pdCB, coverCA, coverCB, gC, pmapC⟩ := equiGCE
  obtain ⟨m, DAs, DBs, pdDA, pdDB, coverDA, coverDB, gD, pmapD⟩ := equiGDE

  let fCAs := fun k ↦ f '' (CAs k)
  let fCBs := fun k ↦ f '' (CBs k)
  let fDAs := fun k ↦ f '' (DAs k)
  let fDBs := fun k ↦ f '' (DBs k)
  let igC := fun k ↦ iso (gC k)
  let igD := fun k ↦ iso (gD k)

  have pdfCA :  ∀ (i j : Fin n), i ≠ j → Disjoint (fCAs i) (fCAs j) := by
    intro i j ineqj
    apply (Set.disjoint_image_iff (Equiv.injective f)).mpr
    exact pdCA i j ineqj

  have pdfDA :  ∀ (i j : Fin m), i ≠ j → Disjoint (fDAs i) (fDAs j) := by
    intro i j ineqj
    apply (Set.disjoint_image_iff (Equiv.injective f)).mpr
    exact pdDA i j ineqj

  have pdfCB :  ∀ (i j : Fin n), i ≠ j → Disjoint (fCBs i) (fCBs j) := by
    intro i j ineqj
    apply (Set.disjoint_image_iff (Equiv.injective f)).mpr
    exact pdCB i j ineqj

  have pdfDB :  ∀ (i j : Fin m), i ≠ j → Disjoint (fDBs i) (fDBs j) := by
    intro i j ineqj
    apply (Set.disjoint_image_iff (Equiv.injective f)).mpr
    exact pdDB i j ineqj

  have coverfCA: ⋃ i, fCAs i = imC := by
    simp [fCAs, imC]
    rw [←coverCA]
    apply Set.image_iUnion.symm

  have coverfDA: ⋃ i, fDAs i = imD := by
    simp [fDAs, imD]
    rw [←coverDA]
    apply Set.image_iUnion.symm

  have coverfCB: ⋃ i, fCBs i = imE := by
    simp [fCBs, imE]
    rw [←coverCB]
    apply Set.image_iUnion.symm

  have coverfDB: ⋃ i, fDBs i = imE := by
    simp [fDBs, imE]
    rw [←coverDB]
    apply Set.image_iUnion.symm

  have ipmapfC: ∀ (i : Fin n), (fun x ↦ igC i • x) '' fCAs i = fCBs i := by
    intro i
    have old: (fun x ↦ gC i • x) '' CAs i = CBs i := pmapC i
    ext y
    constructor
    · intro yinL
      simp at yinL
      obtain ⟨y1, py1⟩ := yinL
      simp [fCBs]
      simp [fCAs] at py1
      have gby1 :_:= good_behavior (f.symm y1) (gC i)
      simp [igC] at py1
      simp at gby1
      rw [py1.right] at gby1
      rw [gby1]
      simp
      rw [←old]
      simp
      exact py1.left
    · intro yinfcbs
      simp [fCAs]
      simp [fCBs] at yinfcbs
      rw [←old] at yinfcbs
      simp at yinfcbs
      obtain ⟨x, px⟩ := yinfcbs
      use f x
      simp
      constructor
      · exact px.left
      · have gbi :_:= (good_behavior x (gC i))
        simp [igC]
        rw [gbi]
        simp [px.right]

  have ipmapfD: ∀ (i : Fin m), (fun x ↦ igD i • x) '' fDAs i = fDBs i := by
    intro i
    have old: (fun x ↦ gD i • x) '' DAs i = DBs i := pmapD i
    ext y
    constructor
    · intro yinL
      simp at yinL
      obtain ⟨y1, py1⟩ := yinL
      simp [fDBs]
      simp [fDAs] at py1
      have gby1 :_:= good_behavior (f.symm y1) (gD i)
      simp [igD] at py1
      simp at gby1
      rw [py1.right] at gby1
      rw [gby1]
      simp
      rw [←old]
      simp
      exact py1.left
    · intro yinfcbs
      simp [fDAs]
      simp [fDBs] at yinfcbs
      rw [←old] at yinfcbs
      simp at yinfcbs
      obtain ⟨x, px⟩ := yinfcbs
      use f x
      simp
      constructor
      · exact px.left
      · have gbi :_:= (good_behavior x (gD i))
        simp [igD]
        rw [gbi]
        simp [px.right]

  have equiHimCimE: Equidecomposible H imC imE :=
    ⟨n, fCAs, fCBs, pdfCA, pdfCB, coverfCA, coverfCB, igC, ipmapfC⟩
  have equiHimDimE: Equidecomposible H imD imE :=
    ⟨m, fDAs, fDBs, pdfDA, pdfDB, coverfDA, coverfDB, igD, ipmapfD⟩

  exact ⟨neimE, imC, imD, imcsubime, imdsubime, disjimcimd, equiHimCimE, equiHimDimE⟩


theorem self_paradoxical_preserved_by_iso {G H : Type*} [Group G] [Group H] :
    SelfParadoxical G → G ≃* H → SelfParadoxical H := by
  simp [SelfParadoxical]
  intro selfparaG iso
  let g_univ := (Set.univ : Set G)
  have cond1 : ∀ x : G, ∀ g : G, (iso g) • (iso x)  = iso (g • x) := by
    intro x g
    simp
  have this: Paradoxical H (iso '' g_univ) :=
    paradoxical_preserved_by_iso g_univ iso iso.toEquiv cond1 selfparaG
  have image_res : iso '' g_univ = (Set.univ : Set H) := by
    ext x
    constructor
    · intro lhs
      simp
    · intro rhs
      simp
      use (iso.invFun x)
      simp
      simp [g_univ]

  rwa [image_res] at this

/-- Our first proof that something is Paradoxical.
All other results will derive from this. -/
lemma free_group_of_rank_two_is_self_paradoxical : SelfParadoxical FG2 := by

  let Dom := (Set.univ : Set FG2)

  constructor
  -- Nonempty ↑Set.univ
  · use (1:FG2)
    simp

  -- ∃ C D, C ⊆ Set.univ ∧ D ⊆ Set.univ ∧ Disjoint C D ∧
  --   Equidecomposible FG2 C Set.univ ∧ Equidecomposible FG2 D Set.univ

  -- let σDom := (fun x ↦ σ * x) '' Dom
  let σDom := {x ∈ Dom | ∃ (tail: List chartype), x.toWord = List.cons (σchar, true) tail}
  let τDom := {x ∈ Dom | ∃ (tail: List chartype), x.toWord = List.cons (τchar, true) tail}
  let σinvDom := {x ∈ Dom | ∃ (tail: List chartype), x.toWord = List.cons (σchar, false) tail}
  let τinvDom := {x ∈ Dom | ∃ (tail: List chartype), x.toWord = List.cons (τchar, false) tail}
  -- let σtimesσinvDom := (fun x ↦ σ * x) '' σinvDom
  -- let τtimesτinvDom := (fun x ↦ τ * x) '' σinvDom
  let C:= σDom ∪ σinvDom
  let D:= τDom ∪ τinvDom
  use C, D

  constructor
  -- C ⊆ Dom
  · simp

  constructor
  -- D ⊆ Dom
  · simp

  constructor
  -- Disjoint C D
  · apply Set.disjoint_iff.mpr
    rintro x ⟨(x_in_sDom | x_in_sinvDom), (x_in_tDom | x_in_tinvDom)⟩
    · --1
      simp [σDom] at x_in_sDom
      simp [τDom] at x_in_tDom
      obtain ⟨ts, ps⟩ := x_in_sDom.right
      obtain ⟨tt, pt⟩ := x_in_tDom.right
      simp [σchar, τchar] at ps pt
      rw [ps] at pt
      simp at pt
    · --2
      simp [σDom] at x_in_sDom
      simp [τinvDom] at x_in_tinvDom
      obtain ⟨ts, ps⟩ := x_in_sDom.right
      obtain ⟨tt, pt⟩ := x_in_tinvDom.right
      simp [σchar, τchar] at ps pt
      rw [ps] at pt
      simp at pt
    · --3
      simp [σinvDom] at x_in_sinvDom
      simp [τDom] at x_in_tDom
      obtain ⟨ts, ps⟩ := x_in_sinvDom.right
      obtain ⟨tt, pt⟩ := x_in_tDom.right
      simp [σchar, τchar] at ps pt
      rw [ps] at pt
      simp at pt
    · --4
      simp [σinvDom] at x_in_sinvDom
      simp [τinvDom] at x_in_tinvDom
      obtain ⟨ts, ps⟩ := x_in_sinvDom.right
      obtain ⟨tt, pt⟩ := x_in_tinvDom.right
      simp [σchar, τchar] at ps pt
      rw [ps] at pt
      simp at pt

  have disσ: σDom ∩ σinvDom = ∅ := by
    simp [σDom, σinvDom]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x xinboth
    simp at xinboth
    obtain ⟨x1, px1⟩ := xinboth.left.right
    obtain ⟨x2, px2⟩ := xinboth.right.right
    rw [px2] at px1
    have head_eq := (List.cons.inj px1).1
    have bool_eq := (Prod.mk.inj head_eq).2
    exact Bool.false_ne_true bool_eq


-- Equidecomposible FG2 C Dom
  let n := 2
  let As := ![σDom, σinvDom]
  let σσinvDom := (fun x ↦ σ * x) '' σinvDom
  let Bs := ![σDom, σσinvDom]
  have pdAs :  (∀ i j : Fin n, (i ≠ j) → Disjoint (As i) (As j)) := by
      intro i j ineqj
      apply Set.disjoint_iff.mpr
      simp
      have branchi : i = 0 ∨ i = 1 := split2 i
      have branchj : j = 0 ∨ j = 1 := split2 j
      obtain i0 | i1 := branchi
      · obtain j0 | j1 := branchj
        · simp [i0, j0] at ineqj
        · simp [i0, j1]
          simp [As]
          exact disσ
      · obtain j0 | j1 := branchj
        · simp [i1, j0]
          simp [As]
          rwa [Set.inter_comm] at disσ
        · simp [i1, j1] at ineqj

  have disσσ: σDom ∩ σσinvDom  = ∅ := by
    simp only [σDom, σσinvDom]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x xinboth
    simp at xinboth
    simp only [σinvDom] at xinboth
    obtain ⟨x1, px1⟩ := xinboth.left.right
    obtain ⟨x2, px2⟩ := xinboth.right.right

    have stepx2: FreeGroup.Red.Step ([(σchar, true)] ++ (σchar, false)::x2)  x2 := by
      exact FreeGroup.Red.Step.cons_not

    have whole_is_reduced : FreeGroup.IsReduced (FreeGroup.toWord (σ⁻¹ * x) ) := by
      exact FreeGroup.isReduced_toWord

    have x2_is_reduced: FreeGroup.IsReduced x2 := by
      rw [px2] at whole_is_reduced
      by_contra cont0
      have ugly:_:= (mt (FreeGroup.isReduced_iff_not_step.mpr)) cont0
      simp at ugly
      obtain ⟨l, pl⟩ := ugly
      have badred: FreeGroup.Red ((σchar, false)::x2) ((σchar, false)::l) :=
        FreeGroup.Red.cons_cons (FreeGroup.Red.Step.to_red pl)
      have badeq: (σchar, false)::l = (σchar, false)::x2 :=
        (FreeGroup.IsReduced.red_iff_eq whole_is_reduced).mp badred

      have so: l.length = x2.length := by
        have better: l = x2 :=  (List.cons_eq_cons.mp badeq).right
        rw [better]
      have diff_len : _:= FreeGroup.Red.Step.length pl
      linarith [so, diff_len]


    have bad :_ := calc FreeGroup.toWord x
      _ = FreeGroup.toWord (σ * (σ⁻¹ * x)) := by simp
      _ = FreeGroup.reduce (FreeGroup.toWord (σ) ++ FreeGroup.toWord (σ⁻¹ * x)) := by
        exact FreeGroup.toWord_mul σ (σ⁻¹ * x)
      _ = FreeGroup.reduce ([((σchar), true)] ++ FreeGroup.toWord (σ⁻¹ * x)) := by
        rw [show σ = FreeGroup.of σchar from rfl, FreeGroup.toWord_of σchar,
          show σchar = (0: Fin 2) from rfl]
      _ = FreeGroup.reduce ([(σchar, true)] ++ (σchar, false)::x2 ) := by rw [px2]
      _ = FreeGroup.reduce (x2) := by apply FreeGroup.reduce.Step.eq stepx2
      _ = x2:= by apply FreeGroup.IsReduced.reduce_eq x2_is_reduced

    have bad3: x2 = (0, true) :: x1 := Eq.trans bad.symm px1
    have bad4: FreeGroup.toWord (σ⁻¹ * x) = (0, false)::(0, true)::x1 := by
      rwa [bad3] at px2

    have step: FreeGroup.Red.Step (FreeGroup.toWord (σ⁻¹ * x)) x1 := by
      rw [bad4]
      exact FreeGroup.Red.Step.cons_not
    let L1 := (0, false) :: (0, not false) ::x1


    exact ((FreeGroup.isReduced_iff_not_step.mp whole_is_reduced) x1) step

  have pdBs :  (∀ i j : Fin n, (i ≠ j) → Disjoint (Bs i) (Bs j)) := by
      intro i j ineqj
      apply Set.disjoint_iff.mpr
      simp
      have branchi : i = 0 ∨ i = 1 := split2 i
      have branchj : j = 0 ∨ j = 1 := split2 j
      obtain i0 | i1 := branchi
      · obtain j0 | j1 := branchj
        · simp [i0, j0] at ineqj
        · simp [i0, j1]
          simp [Bs]
          exact disσσ
      · obtain j0 | j1 := branchj
        · simp [i1, j0]
          simp [Bs]
          rwa [Set.inter_comm] at disσσ
        · simp [i1, j1] at ineqj

  have coverACs : (⋃ i : Fin n, (As i)) = C := by
      simp [As]
      ext x
      constructor
      · rintro ⟨i, pi⟩
        simp at pi
        obtain ⟨y, py⟩ := pi.left
        have branchy : y = 0 ∨ y = 1 := split2 y
        obtain y0 | y1 := branchy
        · simp [y0] at py
          rw [←py] at pi
          simp [C]
          exact Or.inl pi.right
        · simp [y1] at py
          rw [←py] at pi
          simp [C]
          exact Or.inr pi.right
      · intro xinC
        simp [C] at xinC
        rcases xinC with left|right
        · simp
          use 0
          simp
          exact left
        · simp
          use 1
          simp
          exact right

  have σcoverlem: ∀ x∈Dom, x ∈ σDom ∨ x ∈ σσinvDom := by
    intro x xinDom
    rcases (em (x = 1)) with isone | notone
    · have resone: x ∈ σσinvDom := by
        simp [σσinvDom]
        simp [isone]
        simp [σinvDom]
        constructor
        · simp [Dom]
        · use []
          simp [FreeGroup.invRev]
      right
      exact resone
    · set w := FreeGroup.toWord x with wdef
      have notempt :w ≠ [] := by
        rw [wdef]
        apply mt (FreeGroup.toWord_eq_nil_iff.mp)
        exact notone

      set h:= List.head w notempt with hdef
      let xform: w = h::(w.tail) := by
        apply List.eq_cons_of_mem_head?
        simp
        rw [hdef]
        apply List.head?_eq_head notempt
      rw [wdef] at xform

      rcases wopts h with c1 | c2 |c3 |c4
      · left
        simp [σDom]
        constructor
        · exact xinDom
        · use w.tail
          rw [←wdef]
          apply List.eq_cons_of_mem_head?
          simp
          rw [c1] at hdef
          rw [List.head?_eq_head notempt]
          rw [←hdef]
          simp [σchar]
      · right
        simp [σσinvDom]
        simp [σinvDom]
        constructor
        · simp [Dom]
        · use x.toWord
          rw [FreeGroup.toWord_mul]
          simp
          simp [FreeGroup.invRev]
          rw [xform]
          simp
          simp [c2]
      · right
        simp [σσinvDom]
        simp [σinvDom]
        constructor
        · simp [Dom]
        · use x.toWord
          rw [FreeGroup.toWord_mul]
          simp
          simp [FreeGroup.invRev]
          rw [xform]
          simp
          simp [c3]
          tauto
      · right
        simp [σσinvDom]
        simp [σinvDom]
        constructor
        · simp [Dom]
        · use x.toWord
          rw [FreeGroup.toWord_mul]
          simp
          simp [FreeGroup.invRev]
          rw [xform]
          simp
          simp [c4]

  have coverBGCs : (⋃ i : Fin n, (Bs i)) = Dom := by
      simp [Bs]
      ext x
      constructor
      · rintro ⟨i, pi⟩
        simp at pi
        obtain ⟨y, py⟩ := pi.left
        have branchy : y = 0 ∨ y = 1 := split2 y
        obtain y0 | y1 := branchy
        · simp [y0] at py
          rw [←py] at pi
          simp [Dom]
        · simp [y1] at py
          rw [←py] at pi
          simp [Dom]
      · intro xinDom
        rcases (σcoverlem x xinDom) with left | right
        · simp
          use 0
          simp
          exact left
        · simp
          use 1
          simp
          exact right

  have siginv_lem : (fun x ↦ σ⁻¹ * x) ⁻¹' σinvDom = σσinvDom := by
    simp [σσinvDom, σinvDom]

  let g : Fin n → FG2 := ![1, σ]

  have pmap_c :   (∀ i : Fin n, ((fun (x : FG2) ↦ (g i) * x) '' (As i)) = Bs i) := by
    intro i
    rcases split2 i with vzero | vone
    · simp [As, Bs]
      simp [vzero]
      simp [g]
    · simp [As, Bs]
      simp [vone]
      simp [g]
      exact siginv_lem

  have equiCDom: Equidecomposible FG2 C Dom :=
    ⟨n, As, Bs, pdAs, pdBs, coverACs, coverBGCs, g, pmap_c⟩

  constructor

  · exact equiCDom

-- Equidecomposible FG2 D Dom
  let n := 2
  let As := ![τDom, τinvDom]
  let ττinvDom := (fun x ↦ τ * x) '' τinvDom
  let Bs := ![τDom, ττinvDom]
  have disτ: τDom ∩ τinvDom = ∅ := by
    simp [τDom, τinvDom]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x xinboth
    simp at xinboth
    obtain ⟨x1, px1⟩ := xinboth.left.right
    obtain ⟨x2, px2⟩ := xinboth.right.right
    rw [px2] at px1
    have head_eq := (List.cons.inj px1).1
    have bool_eq := (Prod.mk.inj head_eq).2
    exact Bool.false_ne_true bool_eq

  have pdAs :  (∀ i j : Fin n, (i ≠ j) → Disjoint (As i) (As j)) := by
      intro i j ineqj
      apply Set.disjoint_iff.mpr
      simp
      have branchi : i = 0 ∨ i = 1 := split2 i
      have branchj : j = 0 ∨ j = 1 := split2 j
      obtain i0 | i1 := branchi
      · obtain j0 | j1 := branchj
        · simp [i0, j0] at ineqj
        · simp [i0, j1]
          simp [As]
          exact disτ
      · obtain j0 | j1 := branchj
        · simp [i1, j0]
          simp [As]
          rwa [Set.inter_comm] at disτ
        · simp [i1, j1] at ineqj

  have disττ: τDom ∩ ττinvDom  = ∅ := by
    simp only [τDom, ττinvDom]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x xinboth
    simp at xinboth
    simp only [τinvDom] at xinboth
    obtain ⟨x1, px1⟩ := xinboth.left.right
    obtain ⟨x2, px2⟩ := xinboth.right.right

    have stepx2: FreeGroup.Red.Step ([(τchar, true)] ++ (τchar, false)::x2)  x2 := by
      exact FreeGroup.Red.Step.cons_not

    have whole_is_reduced : FreeGroup.IsReduced (FreeGroup.toWord (τ⁻¹ * x) ) := by
      exact FreeGroup.isReduced_toWord

    have x2_is_reduced: FreeGroup.IsReduced x2 := by
      rw [px2] at whole_is_reduced
      by_contra cont0
      have ugly:_:= (mt (FreeGroup.isReduced_iff_not_step.mpr)) cont0
      simp at ugly
      obtain ⟨l, pl⟩ := ugly
      have badred: FreeGroup.Red ((τchar, false)::x2) ((τchar, false)::l) :=
        FreeGroup.Red.cons_cons (FreeGroup.Red.Step.to_red pl)
      have badeq: (τchar, false)::l = (τchar, false)::x2 :=
        (FreeGroup.IsReduced.red_iff_eq whole_is_reduced).mp badred

      have so: l.length = x2.length := by
        have better: l = x2 :=  (List.cons_eq_cons.mp badeq).right
        rw [better]
      have diff_len : _:= FreeGroup.Red.Step.length pl
      linarith [so, diff_len]

    have bad :_ := calc FreeGroup.toWord x
      _ = FreeGroup.toWord (τ * (τ⁻¹ * x)) := by simp
      _ = FreeGroup.reduce (FreeGroup.toWord (τ) ++ FreeGroup.toWord (τ⁻¹ * x)) := by
        exact FreeGroup.toWord_mul τ (τ⁻¹ * x)
      _ = FreeGroup.reduce ([((τchar), true)] ++ FreeGroup.toWord (τ⁻¹ * x)) := by
        rw [show τ = FreeGroup.of τchar from rfl, FreeGroup.toWord_of τchar,
          show τchar = (1: Fin 2) from rfl]
      _ = FreeGroup.reduce ([(τchar, true)] ++ (τchar, false)::x2 ) := by rw [px2]
      _ = FreeGroup.reduce (x2) := by apply FreeGroup.reduce.Step.eq stepx2
      _ = x2:= by apply FreeGroup.IsReduced.reduce_eq x2_is_reduced

    have bad3: x2 = (1, true) :: x1 := Eq.trans bad.symm px1
    have bad4: FreeGroup.toWord (τ⁻¹ * x) = (1, false)::(1, true)::x1 := by
      rwa [bad3] at px2

    have step: FreeGroup.Red.Step (FreeGroup.toWord (τ⁻¹ * x)) x1 := by
      rw [bad4]
      exact FreeGroup.Red.Step.cons_not
    let L1 := (0, false) :: (0, not false) ::x1

    exact ((FreeGroup.isReduced_iff_not_step.mp whole_is_reduced) x1) step

  have pdBs :  (∀ i j : Fin n, (i ≠ j) → Disjoint (Bs i) (Bs j)) := by
      intro i j ineqj
      apply Set.disjoint_iff.mpr
      simp
      have branchi : i = 0 ∨ i = 1 := split2 i
      have branchj : j = 0 ∨ j = 1 := split2 j
      obtain i0 | i1 := branchi
      · obtain j0 | j1 := branchj
        · simp [i0, j0] at ineqj
        · simp [i0, j1]
          simp [Bs]
          exact disττ
      · obtain j0 | j1 := branchj
        · simp [i1, j0]
          simp [Bs]
          rwa [Set.inter_comm] at disττ
        · simp [i1, j1] at ineqj

  have coverADs : (⋃ i : Fin n, (As i)) = D := by

      simp [As]
      ext x
      constructor
      · rintro ⟨i, pi⟩
        simp at pi
        obtain ⟨y, py⟩ := pi.left
        have branchy : y = 0 ∨ y = 1 := split2 y
        obtain y0 | y1 := branchy
        · simp [y0] at py
          rw [←py] at pi
          simp [D]
          exact Or.inl pi.right
        · simp [y1] at py
          rw [←py] at pi
          simp [D]
          exact Or.inr pi.right
      · intro xinC
        simp [D] at xinC
        rcases xinC with left|right
        · simp
          use 0
          simp
          exact left
        · simp
          use 1
          simp
          exact right

  have τcoverlem: ∀ x∈Dom, x ∈ τDom ∨ x ∈ ττinvDom := by
    intro x xinDom
    rcases (em (x = 1)) with isone | notone
    · have resone: x ∈ ττinvDom := by
        simp [ττinvDom]
        simp [isone]
        simp [τinvDom]
        constructor
        · simp [Dom]
        use []
        simp [FreeGroup.invRev]
      right
      exact resone

    set w := FreeGroup.toWord x with wdef
    have notempt :w ≠ [] := by
      rw [wdef]
      apply mt (FreeGroup.toWord_eq_nil_iff.mp)
      exact notone

    set h:= List.head w notempt with hdef
    let xform: w = h::(w.tail) := by
      apply List.eq_cons_of_mem_head?
      simp
      rw [hdef]
      apply List.head?_eq_head notempt
    rw [wdef] at xform

    rcases wopts h with c1 | c2 |c3 |c4
    · right
      simp [ττinvDom]
      simp [τinvDom]
      constructor
      · simp [Dom]
      use x.toWord


      rw [FreeGroup.toWord_mul]
      simp
      simp [FreeGroup.invRev]
      rw [xform]
      simp
      simp [c1]
      simp [τchar]

    --
    · right
      simp [ττinvDom]
      simp [τinvDom]
      constructor
      · simp [Dom]
      use x.toWord


      rw [FreeGroup.toWord_mul]
      simp
      simp [FreeGroup.invRev]
      rw [xform]
      simp
      simp [c2]
    --
    · left
      simp [τDom]
      constructor
      · exact xinDom
      use w.tail
      rw [←wdef]
      apply List.eq_cons_of_mem_head?
      simp
      rw [c3] at hdef
      rw [List.head?_eq_head notempt]
      rw [←hdef]
      simp [τchar]

    --
    · right
      simp [ττinvDom]
      simp [τinvDom]
      constructor
      · simp [Dom]
      use x.toWord
      rw [FreeGroup.toWord_mul]
      simp
      simp [FreeGroup.invRev]
      rw [xform]
      simp
      simp [c4]

  have coverBGDs : (⋃ i : Fin n, (Bs i)) = Dom := by
      simp [Bs]
      ext x
      constructor
      · rintro ⟨i, pi⟩
        simp at pi
        obtain ⟨y, py⟩ := pi.left
        have branchy : y = 0 ∨ y = 1 := split2 y
        obtain y0 | y1 := branchy
        · simp [y0] at py
          rw [←py] at pi
          simp [Dom]
        · simp [y1] at py
          rw [←py] at pi
          simp [Dom]
      · intro xinDom
        rcases (τcoverlem x xinDom) with left | right
        · simp
          use 0
          simp
          exact left
        · simp
          use 1
          simp
          exact right

  have tauinv_lem : (fun x ↦ τ⁻¹ * x) ⁻¹' τinvDom = ττinvDom := by
    simp [ττinvDom, τinvDom]

  let g : Fin n → FG2 := ![1, τ]
  have pmap_d : (∀ i : Fin n, ((fun (x : FG2) ↦ (g i) * x) '' (As i)) = Bs i) := by
    intro i
    rcases split2 i with vzero | vone
    · simp [As, Bs]
      simp [vzero]
      simp [g]
    · simp [As, Bs]
      simp [vone]
      simp [g]
      exact tauinv_lem

  have equiDDom: Equidecomposible FG2 D Dom :=
    ⟨n, As, Bs, pdAs, pdBs, coverADs, coverBGDs, g, pmap_d⟩
  exact equiDDom

/-- Set of points in X fixed by some non-identity element of G. -/
def FixedPoints {X : Type*} (G : Type*) [Group G] [MulAction G X] (E : Set X) : Set X :=
  ⋃ g ∈ (Set.univ : Set G) \ {(1 : G)}, {x ∈ E | g • x = x}

/-- If G is SelfParadoxical and acts on X without any nontrivial fixed points, then
 X is G-Paradoxical. -/
theorem paradoxical_of_action_of_self_paradoxical
    {X : Type*} (G : Type*) [Group G] [MulAction G G] [MulAction G X] (Dom : Set X) :
    (∀ g : G, (f g) '' Dom ⊆ Dom) →
    SelfParadoxical G →
    (¬∃ fp : X, fp ∈ FixedPoints G Dom) →
    Set.Nonempty Dom →
    Paradoxical G Dom := by
    intro eclosed ⟨nEmp, A, B, asube, bsube, disjab, equiADom, equiBDom⟩ nofixed nonemptyDom
    obtain ⟨m, As, Cs, pdAs, pdCs, coverAs, coverCs, gA, pmap_a⟩ := equiADom
    obtain ⟨n, Bs, Ds, pdBs, pdDs, coverBs, coverDs, gB, pmap_b⟩ := equiBDom

    let orbits := { (MulAction.orbit G x) | x ∈ Dom}
    have orbit_containment: ∀O ∈ orbits, O ⊆ Dom := by
      intro O Oinorbits
      intro y yinO
      simp [orbits] at Oinorbits
      obtain ⟨x, px⟩ := Oinorbits
      rw [←px.right] at yinO
      simp [MulAction.orbit] at yinO
      obtain ⟨g, pg⟩ := yinO
      have that: y ∈ f g '' Dom := by
        simp
        use x
        constructor
        · exact px.left
        exact pg
      exact (eclosed g) that


    let orbits_type := {S : Set X // S ∈ orbits}
    let id: orbits_type → Set X := fun x ↦ x.val

    have nonempty :  ∀ (x : orbits_type), ∃ (y:X), y ∈ (id x) := by
      intro x
      simp [id]
      let p := x.property
      obtain ⟨z, px ⟩ := p
      have triv: (1:G) • z ∈ MulAction.orbit G z := by simp
      rw [px.right] at triv
      use (1:G) • z

    have choice_function_exists: ∃ f : orbits_type → X, ∀ (x : orbits_type), f x ∈ id x :=
      Classical.axiom_of_choice nonempty
    obtain ⟨choice, pchoice⟩ := choice_function_exists

    let choice_set := Set.range choice
    have cssubDom: choice_set ⊆ Dom := by
      simp [choice_set]
      intro x xinchoice
      simp  at xinchoice
      obtain ⟨y, py⟩ := xinchoice
      have res:_:= pchoice y
      simp [id] at res
      have cont:_ := orbit_containment y
      simp [orbits] at cont
      have more:_ := cont res
      rwa [py] at more


    have pdinter: ∀ (g h : G), (g ≠ h) → Disjoint (f g '' choice_set) (f h '' choice_set) :=
      by
      intro g h gneh
      apply Set.disjoint_iff.mpr
      intro x ⟨ingimage, inhimage⟩
      simp at ingimage
      simp at inhimage
      obtain ⟨yg, pyg⟩ := ingimage
      obtain ⟨yh, pyh⟩ := inhimage
      have ygindom: yg ∈ Dom := by
        exact cssubDom pyg.left

      have yhindom: yh ∈ Dom := by
        exact cssubDom pyh.left

      have lem: g • yg = h • yh := by
        simp [f] at pyg pyh
        rw [pyg.right, pyh.right]

      have lem2: (h⁻¹ * g ) • yg = yh := calc (h⁻¹ * g) • yg
        _ = h⁻¹ • g • yg := by simp [smul_smul]
        _ = h⁻¹ • h • yh := by rw [lem]
        _ = yh := by simp

      have same: yh ∈ MulAction.orbit G yg := by
        simp [MulAction.orbit]
        use h⁻¹ * g

      have res0: MulAction.orbit G yg = MulAction.orbit G yh := by
        simp [MulAction.orbit_eq_iff.mpr same]


      let orb_yg := MulAction.orbit G yg
      let orb_yg_t : orbits_type := ⟨orb_yg, (by simp [orbits]; use yg)⟩

      let orb_yh := MulAction.orbit G yh
      let orb_yh_t : orbits_type := ⟨orb_yh, (by simp [orbits]; use yh)⟩

      have eq_orbs: orb_yg_t = orb_yh_t := Subtype.ext res0

      have eq: yg = yh := calc yg
        _ = choice (orb_yg_t) := by
          have know: ∃ y : orbits_type, choice y = yg := by
            simp [choice_set] at pyg
            exact pyg.left
          obtain ⟨y, p_yp_is_choice_y⟩ := know
          have so0: (choice y) ∈ (y: Set X) := by apply (pchoice y)
          have so1: yg ∈ (y: Set X) := by rwa [p_yp_is_choice_y] at so0
          have so: y = orb_yg_t := by
            have y_prop: _ := y.property
            obtain ⟨w, pw⟩ := y_prop
            rw  [←pw.right] at so1
            have same_orbs : MulAction.orbit G yg = MulAction.orbit G w :=
              MulAction.orbit_eq_iff.mpr so1
            have vals_match : orb_yg = y.val := by rw [←same_orbs] at pw; exact pw.right
            exact Eq.symm (Subtype.ext vals_match)
          rw [so] at p_yp_is_choice_y
          exact Eq.symm p_yp_is_choice_y

        _ = choice (orb_yh_t) := by rw [eq_orbs]

        _ = yh := by
          have know: ∃ y : orbits_type, choice y = yh := by
            simp [choice_set] at pyh
            exact pyh.left
          obtain ⟨y, p_yp_is_choice_y⟩ := know
          have so0: (choice y) ∈ (y: Set X) := by apply (pchoice y)
          have so1: yh ∈ (y: Set X) := by rwa [p_yp_is_choice_y] at so0
          have so: y = orb_yh_t := by
            have y_prop: _ := y.property
            obtain ⟨w, pw⟩ := y_prop
            rw  [←pw.right] at so1
            have same_orbs : MulAction.orbit G yh = MulAction.orbit G w :=
              MulAction.orbit_eq_iff.mpr so1
            have vals_match : orb_yh = y.val := by rw [←same_orbs] at pw; exact pw.right
            exact Eq.symm (Subtype.ext vals_match)
          rw [so] at p_yp_is_choice_y
          exact p_yp_is_choice_y

      simp [eq] at lem2
      have bad : yh ∈ FixedPoints G Dom := by
        simp [FixedPoints]
        constructor
        · exact yhindom
        use h⁻¹ * g
        constructor
        · by_contra hinvg_is_one
          have hisg: h = g := by exact eq_of_inv_mul_eq_one hinvg_is_one
          exact gneh hisg.symm
        · exact lem2
      exact nofixed ⟨yh, bad⟩


    let star : Set G → Set X := fun (S : Set G) ↦ ⋃ g ∈ S, f g '' choice_set
    have star_in_dom: ∀ H : Set G, star H ⊆ Dom := by
      intro H
      intro x xin
      simp [star] at xin
      obtain ⟨g, ginH, y, yinchoice, piy⟩ := xin
      rw [←piy]
      have yindom: y ∈ Dom := cssubDom yinchoice
      have better: f g y ∈ f g '' Dom := by
        simp
        use y
      exact (eclosed g) better

    let As' := fun k : Fin m ↦ star (As k)
    let Bs' := fun k : Fin n ↦ star (Bs k)
    let gA' := gA

    let gB' := gB
    let C : Set X := ⋃ i, As' i
    let D : Set X := ⋃ i, Bs' i

    have csube: C ⊆ Dom := by
      simp [C]
      intro i
      simp [As', star_in_dom]
    have dsube: D ⊆ Dom := by
      simp [D]
      intro i
      simp [Bs', star_in_dom]

    have disjcd: Disjoint C D := by
      simp [C, D]
      simp [As', Bs']
      simp [star]
      intro i
      intro j
      intro gbi gbi_in_bsi
      intro gai gai_in_asi
      have neq: gai ≠ gbi := by
        by_contra badeq
        let x := gai
        have xinA: x ∈ A := by
          rw [←coverAs]
          simp [Set.mem_iUnion]
          use j
        have xinB: x ∈ B := by
          rw [←coverBs]
          simp [Set.mem_iUnion]
          use i
          simp [x]
          rw [badeq]
          exact gbi_in_bsi

        exact Set.disjoint_iff.mp disjab ⟨xinA, xinB⟩

      exact pdinter gai gbi neq

    have equiCE : Equidecomposible G C Dom := by
      let Xs' (k : Fin m) := (f (gA k)) '' (As' k)
      have pdAs': (∀ i j : Fin m, (i ≠ j) → Disjoint (As' i) (As' j)) := by
        intro i j inej
        apply Set.disjoint_iff.mpr
        simp only [As']
        simp only [star]
        intro x xinBoth
        simp
        simp [Set.mem_iUnion] at xinBoth
        obtain ⟨g1, g1inG, c1, c1inc, pg1⟩ := xinBoth.left
        obtain ⟨g2, g2inG, c2, c2inc, pg2⟩ := xinBoth.right
        have sameg: g1 = g2 := by
          by_contra g1neg2
          have dischoice: _ := pdinter g1 g2 g1neg2
          have choicedisj : _ := Set.disjoint_iff.mp dischoice

          have xinim1 : x ∈ ((f g1) '' choice_set) := by
            simp
            use c1

          have xinim2 : x ∈ ((f g2) '' choice_set) := by
            simp
            use c2

          exact choicedisj ⟨xinim1, xinim2⟩
        have Asdisj:_:= pdAs i j inej
        rw [←sameg] at g2inG
        exact (Set.disjoint_iff.mp Asdisj) ⟨g1inG, g2inG⟩

      have pdXs': (∀ i j : Fin m, (i ≠ j) → Disjoint (Xs' i) (Xs' j)) := by
        intro i j inej
        apply Set.disjoint_iff.mpr
        simp only [Xs']
        intro x xinBoth
        simp
        simp at xinBoth
        obtain ⟨a1, a1inA, pa1⟩ := xinBoth.left
        obtain ⟨a2, a2inA, pa2⟩ := xinBoth.right
        simp [As', star] at a1inA
        simp [As', star ] at a2inA
        obtain ⟨g1, g1inG, c1, c1incs, pg1⟩ := a1inA
        obtain ⟨g2, g2inG, c2, c2incs, pg2⟩ := a2inA
        rw [← pg1] at pa1
        rw [← pg2] at pa2
        have eqggs : (gA i) * g1 = (gA j) * g2 := by
          by_contra ggsne
          have disjgg:_:= pdinter ((gA i) * g1) ((gA j) * g2) ggsne
          have eqdisj:_ := Set.disjoint_iff.mp disjgg
          have xinl : x ∈ (f ((gA i) * g1)) '' choice_set := by
            simp
            use c1
            constructor
            · exact c1incs
            simp [f]
            simp [f] at pa1
            rw [←mul_smul] at pa1
            exact pa1

          have xinr : x ∈ (f ((gA j) * g2)) '' choice_set := by
            simp
            use c2
            constructor
            · exact c2incs
            simp [f]
            simp [f] at pa2
            rw [←mul_smul] at pa2
            exact pa2
          exact eqdisj ⟨xinl, xinr⟩

        let y := (gA i) * g1
        have yincsi: y ∈ (Cs i) := by
          rw [← pmap_a i]
          simp [y]
          exact g1inG
        have yincsj: y ∈ (Cs j) := by
          rw [← pmap_a j]
          simp [y]
          rw [eqggs]
          simp
          exact g2inG
        have disjcs := pdCs i j inej
        exact Set.disjoint_iff.mp disjcs ⟨yincsi, yincsj⟩

      have coverAs' : (⋃ i : Fin m, (As' i)) = C := by
        simp [As', C]

      have coverXs' : (⋃ i : Fin m, (Xs' i)) = Dom := by
        simp [Xs']
        simp [As']
        simp [star]
        ext x
        constructor
        · intro xinunion
          simp [Set.mem_iUnion] at xinunion
          obtain ⟨i, g, ginasi, c, cincs, pigc⟩ := xinunion
          have int : f g c ∈ Dom := by
            have that: f g c ∈ f g '' Dom := by
              simp
              use c
              constructor
              · exact cssubDom cincs
              rfl
            exact (eclosed (g)) that
          have int2 : x ∈ f (gA i) '' Dom := by
            rw [←pigc]
            simp
            use (f g c)
          exact (eclosed (gA i)) int2
        --
        intro xindom
        simp [Set.mem_iUnion]
        let orbit_set := MulAction.orbit G x
        have orbit_prop : orbit_set ∈ orbits := by
          simp [orbits]
          simp [orbit_set]
          use x
        let orbit: orbits_type := ⟨orbit_set, orbit_prop⟩
        set c := choice (orbit) with cdef
        have pc :_:= pchoice orbit
        rw [←cdef] at pc
        simp [id] at pc
        simp [orbit] at pc
        simp [orbit_set] at pc
        simp [MulAction.orbit] at pc

        obtain ⟨g, pg⟩ := pc

        have that: ∃ g : G, f g c = x := by
          use g⁻¹
          simp [f]
          rw [←pg]
          simp

        obtain ⟨g, pg⟩ := that
        have ginuniv: g ∈ Set.univ := by simp
        rw [←coverCs] at ginuniv
        simp [Set.mem_iUnion] at ginuniv
        obtain ⟨i, pi⟩ := ginuniv
        rw [←pmap_a i] at pi
        simp at pi
        use i
        use ((gA i)⁻¹ * g)
        constructor
        · exact pi
        use c
        constructor
        · simp [choice_set]
          use orbit
        rw [←pg]
        simp [f]
        rw [←mul_smul]
        simp

      have pmap_A :   (∀ i : Fin m, (f (gA i) '' (As' i)) = (Xs' i)) := by
        intro i
        simp [As', Xs']

      exact ⟨m, As', Xs', pdAs', pdXs', coverAs', coverXs', gA, pmap_A⟩

    have equiDE : Equidecomposible G D Dom := by
      let Ys' (k : Fin n) := (f (gB k)) '' (Bs' k)
      have pdBs': (∀ i j : Fin n, (i ≠ j) → Disjoint (Bs' i) (Bs' j)) := by
        intro i j inej
        apply Set.disjoint_iff.mpr
        simp only [Bs']
        simp only [star]
        intro x xinBoth
        simp
        simp [Set.mem_iUnion] at xinBoth
        obtain ⟨g1, g1inG, c1, c1inc, pg1⟩ := xinBoth.left
        obtain ⟨g2, g2inG, c2, c2inc, pg2⟩ := xinBoth.right
        have sameg: g1 = g2 := by
          by_contra g1neg2
          have dischoice: _ := pdinter g1 g2 g1neg2
          have choicedisj : _ := Set.disjoint_iff.mp dischoice

          have xinim1 : x ∈ ((f g1) '' choice_set) := by
            simp
            use c1

          have xinim2 : x ∈ ((f g2) '' choice_set) := by
            simp
            use c2

          exact choicedisj ⟨xinim1, xinim2⟩
        have Bsdisj:_:= pdBs i j inej
        rw [←sameg] at g2inG
        exact (Set.disjoint_iff.mp Bsdisj) ⟨g1inG, g2inG⟩

      have pdYs' :  (∀ i j : Fin n, (i ≠ j) → Disjoint (Ys' i) (Ys' j)) := by
        intro i j inej
        apply Set.disjoint_iff.mpr
        simp only [Ys']
        intro x xinBoth
        simp
        simp at xinBoth
        obtain ⟨b1, b1inB, pb1⟩ := xinBoth.left
        obtain ⟨b2, b2inB, pb2⟩ := xinBoth.right
        simp [Bs', star] at b1inB
        simp [Bs', star ] at b2inB
        obtain ⟨g1, g1inG, c1, c1incs, pg1⟩ := b1inB
        obtain ⟨g2, g2inG, c2, c2incs, pg2⟩ := b2inB
        rw [← pg1] at pb1
        rw [← pg2] at pb2
        have eqggs : (gB i) * g1 = (gB j) * g2 := by
          by_contra ggsne
          have disjgg:_:= pdinter ((gB i) * g1) ((gB j) * g2) ggsne
          have eqdisj:_ := Set.disjoint_iff.mp disjgg
          have xinl : x ∈ (f ((gB i) * g1)) '' choice_set := by
            simp
            use c1
            constructor
            · exact c1incs
            simp [f]
            simp [f] at pb1
            rw [←mul_smul] at pb1
            exact pb1

          have xinr : x ∈ (f ((gB j) * g2)) '' choice_set := by
            simp
            use c2
            constructor
            · exact c2incs
            simp [f]
            simp [f] at pb2
            rw [←mul_smul] at pb2
            exact pb2
          exact eqdisj ⟨xinl, xinr⟩

        let y := (gB i) * g1
        have yincsi: y ∈ (Ds i) := by
          rw [← pmap_b i]
          simp [y]
          exact g1inG
        have yincsj: y ∈ (Ds j) := by
          rw [← pmap_b j]
          simp [y]
          rw [eqggs]
          simp
          exact g2inG
        have disjcs := pdDs i j inej
        exact Set.disjoint_iff.mp disjcs ⟨yincsi, yincsj⟩

      have coverBs' : (⋃ i : Fin n, (Bs' i)) = D := by
        simp [Bs', D]

      have coverYs' : (⋃ i : Fin n, (Ys' i)) = Dom := by

        simp [Ys']
        simp [Bs']
        simp [star]
        ext x
        constructor
        · intro xinunion
          simp [Set.mem_iUnion] at xinunion
          obtain ⟨i, g, ginbsi, c, cincs, pigc⟩ := xinunion
          have int : f g c ∈ Dom := by
            have that: f g c ∈ f g '' Dom := by
              simp
              use c
              constructor
              · exact cssubDom cincs
              rfl
            exact (eclosed (g)) that
          have int2 : x ∈ f (gB i) '' Dom := by
            rw [←pigc]
            simp
            use (f g c)
          exact (eclosed (gB i)) int2
        --
        intro xindom
        simp [Set.mem_iUnion]
        let orbit_set := MulAction.orbit G x
        have orbit_prop : orbit_set ∈ orbits := by
          simp [orbits]
          simp [orbit_set]
          use x
        let orbit: orbits_type := ⟨orbit_set, orbit_prop⟩
        set c := choice (orbit) with cdef
        have pc :_:= pchoice orbit
        rw [←cdef] at pc
        simp [id] at pc
        simp [orbit] at pc
        simp [orbit_set] at pc
        simp [MulAction.orbit] at pc

        obtain ⟨g, pg⟩ := pc

        have that: ∃ g : G, f g c = x := by
          use g⁻¹
          simp [f]
          rw [←pg]
          simp

        obtain ⟨g, pg⟩ := that
        have ginuniv: g ∈ Set.univ := by simp
        rw [←coverDs] at ginuniv
        simp [Set.mem_iUnion] at ginuniv
        obtain ⟨i, pi⟩ := ginuniv
        rw [←pmap_b i] at pi
        simp at pi
        use i
        use ((gB i)⁻¹ * g)
        constructor
        · exact pi
        use c
        constructor
        · simp [choice_set]
          use orbit
        rw [←pg]
        simp [f]
        rw [←mul_smul]
        simp

      have pmap_B :   (∀ i : Fin n, (f (gB i) '' (Bs' i)) = (Ys' i)) := by
        intro i
        simp [Bs', Ys']

      exact ⟨n, Bs', Ys', pdBs', pdYs', coverBs', coverYs', gB, pmap_B⟩

    exact ⟨nonemptyDom, C, D, csube, dsube, disjcd, equiCE, equiDE⟩


set_option maxHeartbeats 1000000 in
-- Theorem is slow.
/-- We can find a countable subset of the 2-sphere such that removing it results in
a set that is paradoxical under SO(3). -/
theorem hausdorff_paradox : ∃ D : Set R3, (D ⊆ S2 ∧ Countable D ∧ Paradoxical SO3 (S2 \ D)) := by

  have self_para_embed : SelfParadoxical SATO :=
    self_paradoxical_preserved_by_iso free_group_of_rank_two_is_self_paradoxical sato_fg3_iso

  have subgroup_countable : Countable SATO := Countable.of_equiv FG2 sato_fg3_iso

  let SATO_sub_1 := ((SATO : Set SO3) \ {(1 : SO3)})
  have each_fixed_countable : ∀g ∈ SATO_sub_1, Countable {x ∈ S2 | g • x = x} := by
    intro g g_in_embed
    have gnotone : g≠ 1 := by
      simp [SATO_sub_1] at g_in_embed
      exact g_in_embed.right

    let case := {x | x ∈ S2 ∧ g • x = x}
    have num_fixed : case = ∅ ∨ Nat.card case = 2 := fixed_lemma (g:SO3) gnotone
    rcases num_fixed with eqz | nez
    · simp only [case] at eqz
      rw [eqz]
      simp
    --
    have is_finite: Finite case := by
      exact (Nat.card_ne_zero.mp (by simp [nez])).right
    exact Finite.to_countable

  -- The set of non-trivial fixed points
  let D : Set R3 := ⋃ g ∈ (SATO_sub_1), {x ∈ S2 | g • x = x}
  have dsubS2 : D ⊆ S2 := by simp [D]
  have countable_d: Countable D := by
    apply Set.Countable.biUnion
    · have ub_card_ss1: (Cardinal.mk SATO_sub_1) ≤ Cardinal.mk SATO  := by
        have sso_ss: SATO_sub_1 ⊆ SATO := by
          intro x xinlhs
          simp [SATO_sub_1] at xinlhs
          exact xinlhs.left

        apply Cardinal.mk_le_mk_of_subset sso_ss
      have ub_card_s: (Cardinal.mk SATO) ≤ Cardinal.aleph0  := by
        exact Cardinal.le_aleph0_iff_set_countable.mpr subgroup_countable
      exact Cardinal.le_aleph0_iff_set_countable.mp (le_trans ub_card_ss1 ub_card_s)
    exact each_fixed_countable

  have p_closure : ∀ (g : SATO), (f g) '' (S2 \ D) ⊆ (S2 \ D) := by
    intro g
    rcases (em (g = 1)) with geq1 | gnotone
    · simp [geq1]
      simp [f]
    ---
    have ginss1: g.val ∈ SATO_sub_1 := by
      simp [SATO_sub_1]
      exact gnotone
    rintro _ ⟨x, xinS2mD, rfl⟩
    by_contra bad
    set im := g • x with imdef
    have im_in_s2: im ∈ S2 := by
      have closed:_:= so3_fixes_s2 g.val
      simp [im]
      simp [f] at closed
      have bad:_:= closed (xinS2mD.left)
      simp at bad
      exact bad

    have im_in_D: im ∈ D := by
      by_contra imnotinD
      exact bad ⟨im_in_s2, imnotinD⟩
    have dfining:  ∃h∈SATO_sub_1, h • im = im := by
      simp only [D, Set.mem_iUnion] at im_in_D
      obtain ⟨h, h_in_sub, h_fixes⟩ := im_in_D
      use h, h_in_sub
      exact h_fixes.right

    --have imdeffull := im = g • x
    obtain ⟨h, ph⟩ := dfining
    let h_sato: SATO := ⟨h, ph.left.left⟩
    have phr : h_sato • (g • x) = g • x := by
      simp [h_sato]
      simp [im] at ph
      exact ph.right
    rw [imdef] at ph
    let h' := g⁻¹ * h_sato * g
    have hpno: h' ≠ 1 := by
      by_contra conjeqone
      simp [h'] at conjeqone
      have bad: _:= calc h_sato
        _ = (g * g⁻¹) * h_sato * (g * g⁻¹) := by simp
        _ = g * (g⁻¹ * h_sato * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [conjeqone]
        _ = 1 := by simp
      have butnot:  h_sato ≠ 1 := by
        simp [SATO_sub_1] at ph
        simp [h_sato]
        exact ph.left.right
      exact butnot bad

    have also : h' • x = x := calc h' • x
      _ = ((g⁻¹ * h_sato) * g) • x := by simp [h']
      _ = (g⁻¹ * h_sato) • (g • x) := by exact mul_smul (g⁻¹ * h_sato) g x
      _ = (g⁻¹  • (h_sato  • (g • x) )):= by exact mul_smul g⁻¹ h_sato im
      _ = (g⁻¹) • (g • x) := by rw [phr]
      _ = (g⁻¹ * g) • x := by exact (mul_smul g⁻¹ g x).symm
      _ = 1 • x := by simp
      _ = x := by simp

    have bad2 : x ∈ D := by
      simp [D]
      constructor
      · exact xinS2mD.left
      use h'
      constructor
      · use h'.val.prop
        simp
        simp [SATO_sub_1]
        exact hpno
      exact also

    exact xinS2mD.right bad2

  have ub_card_D: (Cardinal.mk D) ≤ Cardinal.aleph0  := by
    exact Cardinal.le_aleph0_iff_set_countable.mpr countable_d

  have nonempty_s2md: Set.Nonempty (S2 \ D) := by
    apply Cardinal.diff_nonempty_of_mk_lt_mk
    exact lt_of_le_of_lt ub_card_D lb_card_s2

  have nofixed: (¬∃ fp, fp ∈ (FixedPoints SATO (S2 \ D))) := by
    rintro ⟨fp, pfp ⟩
    rw [FixedPoints, Set.mem_iUnion] at pfp
    obtain ⟨g, gp⟩ := pfp
    rw [Set.mem_iUnion] at gp
    simp at gp
    have gnotone: g≠1 := gp.right.left
    let g_prop: _ := g.property
    have fp_in_D: fp ∈ D:= by
      simp [D]
      constructor
      · exact gp.left.left
      · use g
        constructor
        · have :_:=g.val.prop
          use this
          simp
          constructor
          · exact g_prop
          simp [gnotone]
        exact gp.right.right

    exact gp.left.right fp_in_D

  -- Paradoxical on the subtype
  have para_subtype : Paradoxical SATO (S2 \ D) :=
    paradoxical_of_action_of_self_paradoxical
    SATO
    (S2 \ D)
    p_closure
    self_para_embed
    nofixed
    nonempty_s2md

  have para: Paradoxical SO3 (S2 \ D) :=
    paradoxical_of_supergroup_of_paradoxical SO3 SATO (S2 \ D) para_subtype

  exact ⟨D, dsubS2, countable_d, para⟩

/-- A series of lemmas showing that when considering the paradoxicality of a set E
 certain subsets S ⊆ E can be "absorbed" into E, specifically
 that E is equidcomposible with E \ S. -/
lemma absorption_lemma_1 {X : Type*} (G : Type*) [Group G] [MulAction G X] (E : Set X) (S : Set X) :
    (∃ D : Set X, (D ⊆ E) ∧ (S ⊆ D) ∧ ∃ ρ : G, (f ρ) '' D = D \ S) →
    Equidecomposible G E (E \ S) := by

    rintro ⟨D, DsubE, SsubD, ρ, rho_d⟩

    let As := ![(E \ D), D]
    let Bs := ![(E \ D), D \ S]
    have pdA : ∀i j : Fin 2, (i ≠ j) → Disjoint (As i) (As j) := by
      intro i j ineqj
      apply Set.disjoint_iff.mpr
      simp
      have branchi : i = 0 ∨ i = 1 := split2 i
      have branchj : j = 0 ∨ j = 1 := split2 j
      obtain i0 | i1 := branchi
      · obtain j0 | j1 := branchj
        · simp [i0, j0] at ineqj
        · simp [i0, j1]
          simp [As]
      · obtain j0 | j1 := branchj
        · simp [i1, j0]
          simp [As]
        · simp [i1, j1] at ineqj

    have pdB : ∀i j : Fin 2, (i ≠ j) → Disjoint (Bs i) (Bs j) := by
      intro i j ineqj
      apply Set.disjoint_iff.mpr
      simp
      have branchi : i = 0 ∨ i = 1 := split2 i
      have branchj : j = 0 ∨ j = 1 := split2 j
      obtain i0 | i1 := branchi
      · obtain j0 | j1 := branchj
        · simp [i0, j0] at ineqj
        · simp [i0, j1]
          simp [Bs]
          ext x
          constructor
          · intro lhs
            simp
            absurd lhs.left.right lhs.right.left
            trivial
          · simp
      · obtain j0 | j1 := branchj
        · simp [i1, j0]
          simp [Bs]
          ext x
          constructor
          · intro lhs
            simp
            absurd (lhs.left.left)
            exact lhs.right.right
          · simp
        · simp [i1, j1] at ineqj

    have coverA: ⋃ i, As i = E := by
      simp [As]
      ext x
      constructor
      · rintro ⟨i, pi⟩
        simp at pi
        rcases pi.left with left | right
        · rw [left] at pi
          exact DsubE pi.right
        · rw [right] at pi
          exact pi.right.left
      · intro inE
        rcases (em (x∈D)) with left | right
        · simp
          exact Or.inr left
        · simp
          exact Or.inl ⟨inE, right⟩

    have coverB: ⋃ i, Bs i = (E \ S) := by
      simp [Bs]
      ext x
      constructor
      · rintro ⟨i, pi⟩
        simp at pi
        rcases pi.left with left | right
        · rw [left] at pi
          have lem : x ∈ E := DsubE pi.right.left
          have lem2 :_ := pi.right.right
          simp [lem]
          exact lem2
        · rw [right] at pi
          have notlem : x ∉ S := by
            intro xinS
            exact pi.right.right (SsubD xinS)
          exact ⟨pi.right.left, notlem⟩
      · intro xinEmS
        rcases (em (x∈D)) with inD | notinD
        · simp
          exact Or.inr ⟨inD, xinEmS.right⟩
        · simp
          exact Or.inl ⟨xinEmS.left, notinD⟩

    let g := ![(1 : G), ρ]

    have pmap : ∀ i : Fin 2, (fun x ↦ (g i) • x) '' (As i) = (Bs i) := by
      intro i
      have lem: i = 0 ∨ i = 1 := split2 i
      rcases lem with zero | one
      · simp [As, Bs]
        simp [g]
        simp [zero]
      · simp [one]
        simp [g]
        simp [As, Bs]
        exact rho_d

    exact ⟨2, As, Bs, pdA, pdB, coverA, coverB, g, pmap⟩

lemma absorption_lemma_2 {X : Type*} (G : Type*) [Group G] [MulAction G X] (E : Set X) (S : Set X) :
    (∃ ρ : G, (∀ i : ℕ, (f ρ)^[i] '' S ⊆ E) ∧ (∀ i : ℕ, Disjoint S ((f ρ)^[i+1] '' S))) →
    Equidecomposible G E (E \ S) := by
    rintro ⟨ρ, sube, disj⟩
    let D := ⋃ k, (f ρ)^[k] '' S
    have pD: (∃ D : Set X, (D ⊆ E) ∧ (S ⊆ D) ∧ ∃ρ : G, (f ρ) '' D = D \ S ) := by
      use D
      constructor
      · --  D ⊆ E
        simp [D]
        intro i
        apply Set.image_subset_iff.mp
        exact sube i
      · constructor
        · simp [D]
          intro d dinS
          simp
          use 0
          simp
          exact dinS
        · use ρ
          ext y
          constructor
          · intro yinimg
            simp [D] at yinimg
            obtain ⟨i, pi⟩ := yinimg
            obtain ⟨x, px⟩ := pi
            have lem2: y = (f ρ) (f ρ)^[i] x := px.right.symm
            have yinD: y ∈ D := by
              simp [D]
              use i + 1
              use x
              constructor
              · exact px.left
              · rw [Function.iterate_succ_apply' (f ρ) i x]
                exact lem2.symm
            have ynotinS : y ∉ S := by
              intro yinS
              have dlem:_ := (disj i)
              simp at dlem
              let s:= ((fun a ↦ (f ρ)^[i] (f ρ a)) '' S)
              have slem: y ∈ s := by
                simp [s]
                use x
                constructor
                · exact px.left
                · have l1: (f ρ)^[i.succ] x = y := by
                    let r := px.right
                    rw [←Function.iterate_succ_apply' (f ρ) i x] at r
                    exact r
                  rw [Function.iterate_succ_apply (f ρ) i x] at l1
                  exact l1

              simp [Set.disjoint_iff] at dlem
              have bad: y ∈ S ∩ s := by
                exact ⟨yinS, slem⟩
              have badbad: y ∈ (∅: Set X) := by
                rw [←dlem]
                exact bad
              simp at badbad

            exact ⟨yinD, ynotinS⟩
          · intro yindms
            simp [D] at yindms
            obtain ⟨i, x, pi⟩ := yindms.left
            have ipos: i ≠ 0 := by
              intro iiszero
              rw [iiszero] at pi
              simp at pi
              rw [pi.right] at pi
              exact yindms.right pi.left
            have othersucc : ∃ j : ℕ, (i = j + 1) := by exact Nat.exists_eq_succ_of_ne_zero ipos
            obtain ⟨j, pj⟩  := othersucc
            rw [pj] at pi
            simp [D]
            use j
            use x
            constructor
            · exact pi.left
            · rw [Function.iterate_succ_apply' (f ρ) j] at pi
              exact pi.right

    exact absorption_lemma_1 G E S pD

lemma absorption_lemma_3 {X : Type*} (G : Type*) [Group G] [MulAction G X] (E : Set X) (S : Set X) :
    (∃ F : ℝ → G, Countable (Bad F S) ∧ (∀ r : ℝ, orbit (F r) S ⊆ E)) →
    Equidecomposible G E (E \ S) := by

  rintro ⟨F, countable_bad, containment⟩

  have s_sub_e : S⊆E := by
    intro s s_in_S
    let g := F 0
    have lem: orbit g S ⊆ E := containment 0
    simp [orbit] at lem
    exact (lem 0) s_in_S


  have lem_angle : Set.Nonempty ((Set.univ : Set ℝ) \ Bad F S) := by

    have bad_ub : Cardinal.mk (Bad F S) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr countable_bad

    have uncountable_reals : Uncountable ↑(Set.univ : Set ℝ) := by
      rw [← not_countable_iff]
      intro h
      have : Set.Countable (Set.univ : Set ℝ) := Set.countable_coe_iff.mpr h
      exact Cardinal.not_countable_real this

    have card_reals : Cardinal.aleph0 < Cardinal.mk (Set.univ : Set ℝ) :=
      Cardinal.aleph0_lt_mk_iff.mpr uncountable_reals

    apply Cardinal.diff_nonempty_of_mk_lt_mk
    exact lt_of_le_of_lt bad_ub card_reals

  let ρ_angle := Classical.choose lem_angle
  let ρ_spec := Classical.choose_spec lem_angle
  have not_bad: ρ_angle ∉ Bad F S := by
    simp [ρ_angle]
    exact ρ_spec.right

  let ρ := F ρ_angle

  have cond1 : (∀ i : ℕ, (f ρ)^[i] '' S ⊆ E) := by
    have lem0:_ := containment ρ_angle
    simp [orbit] at lem0
    intro i
    have lem1:_:= lem0 i
    simp [ρ]
    exact lem1

  have cond2 : (∀ i : ℕ , Disjoint S  ((f ρ)^[i+1] '' S)) := by
    intro i
    simp
    apply Set.disjoint_iff.mpr
    intro bad ⟨bad_in_left, bad_in_right⟩
    simp
    have trouble: ρ_angle ∈ Bad F S:= by
      simp [Bad]
      use i + 1
      constructor
      · norm_num
      simp at bad_in_right
      obtain ⟨x, px⟩ := bad_in_right
      use x
      constructor
      · exact px.left
      · rw [←Function.iterate_succ_apply (f ρ) i x] at px
        rw [←px.right] at bad_in_left
        simp only [ρ] at bad_in_left
        exact bad_in_left

    exact not_bad trouble

  exact absorption_lemma_2 G E S ⟨ρ, cond1, cond2⟩

/-- Our first application of absorption:
  We can absorb any countable subset of the 2-sphere. -/
lemma S2_equidecomposible_of_S2_minus_countable :
∀ S : Set R3, (S ⊆ S2 ∧ Countable S → Equidecomposible SO3 (S2 \ S) S2) := by

  intro S
  rintro ⟨subset_of_s2, countable_S⟩

  let mS := {-x | x ∈ S}

  have countable_mS: Countable mS := by
    simp [mS]
    apply Set.Countable.image countable_S

  let S2plus := S ∪ mS
  have ub_card_plus : (Cardinal.mk S2plus) ≤ Cardinal.aleph0 := by
    simp [S2plus]
    apply Set.countable_union.mpr
    constructor
    · exact countable_S
    · exact countable_mS

  have lem: Set.Nonempty (S2 \ S2plus) := by
    apply Cardinal.diff_nonempty_of_mk_lt_mk
    exact lt_of_le_of_lt ub_card_plus lb_card_s2

  let spec := Classical.choose_spec lem

  let axis: S2 := ⟨Classical.choose lem, (spec).left⟩
  have polelem1: axis.val ∉ S := by
    by_contra bad
    have so: axis.val ∈ S2plus := Or.inl bad
    simp [axis] at so
    exact spec.right so

  have polelem2: -axis.val ∉ S := by
    by_contra bad
    have inv_bad: axis.val ∈ mS := by
      simp [mS]
      use -axis
      constructor
      · exact bad
      · simp

    have so: axis.val ∈ S2plus := Or.inr inv_bad
    simp [axis] at so
    exact spec.right so

  let axis_spec := (Classical.choose_spec lem).left
  let F:= (fun θ ↦ rot axis θ)
  have countbad: Countable (Bad F S) :=
    countable_bad_rots S axis ⟨subset_of_s2, countable_S, polelem1, polelem2⟩

  exact equidecomposibility_symm
    (absorption_lemma_3 SO3 S2 S
      ⟨(fun θ ↦ rot axis θ), countbad, (rot_containment_general axis subset_of_s2)⟩)

/-- First we prove a simpler version of the main theorem on just the 2-sphere. -/
theorem banach_tarski_paradox_s2 : Paradoxical SO3 S2 := by
  obtain ⟨D, hausD_sub, hausD_countable, hausD_para⟩ := hausdorff_paradox
  have equi: Equidecomposible SO3 (S2 \ D) S2 :=
    S2_equidecomposible_of_S2_minus_countable D ⟨hausD_sub, hausD_countable⟩
  exact paradoxical_of_equidecomposible_of_paradoxical SO3 (S2 \ D) S2 hausD_para equi

/-- Next we extend the claim to the solid ball minus the origin. -/
theorem banach_tarski_paradox_B3_minus_origin : Paradoxical SO3 B3min := by

  obtain ⟨_, E, F, esubs2, fsubs2, disjef, equiES2, equiFS2⟩ := banach_tarski_paradox_s2

  -- Get the equidecomposibility decompositions
  obtain ⟨m, As, Bs, pdAs, pdBs, coverAs, coverBs, gAB, ABmap⟩ := equiES2
  obtain ⟨n, Cs, Ds, pdCs, pdDs, coverCs, coverDs, gCD, CDmap⟩ := equiFS2

  let As_as_S2 : Fin m → S2_sub := fun k ↦ ⟨As k, (by
        have lem:_ := Set.subset_iUnion As k
        rw [coverAs] at lem

        exact subset_trans lem esubs2
      )⟩
  let Bs_as_S2 : Fin m → S2_sub := fun k ↦ ⟨Bs k, (by
        have lem:_ := Set.subset_iUnion Bs k
        rwa [coverBs] at lem
      )⟩
  let Cs_as_S2 : Fin n → S2_sub := fun k ↦ ⟨Cs k, (by
        have lem:_ := Set.subset_iUnion Cs k
        rw [coverCs] at lem

        exact subset_trans lem fsubs2
      )⟩
  let Ds_as_S2 : Fin n → S2_sub := fun k ↦ ⟨Ds k, (by
        have lem:_ := Set.subset_iUnion Ds k
        rwa [coverDs] at lem
      )⟩

  let As' := fun (k : Fin m) ↦ trunc_cone (As_as_S2 k)
  let Bs' := fun (k : Fin m) ↦ trunc_cone (Bs_as_S2 k)

  let Cs' := fun (k : Fin n) ↦ trunc_cone (Cs_as_S2 k)
  let Ds' := fun (k : Fin n) ↦ trunc_cone (Ds_as_S2 k)

  let E' := trunc_cone ⟨E, esubs2⟩
  let F' := trunc_cone ⟨F, fsubs2⟩
  let S2' := trunc_cone ⟨S2, by simp⟩

  have pdAs': ∀ (i j : Fin m), (i≠j → Disjoint (As' i) (As' j)) := by
    exact disj_lemma m As_as_S2 pdAs

  have pdBs': ∀ (i j : Fin m), (i≠j → Disjoint (Bs' i) (Bs' j)) := by
    exact disj_lemma m Bs_as_S2 pdBs

  have pdCs': ∀ (i j : Fin n), (i≠j → Disjoint (Cs' i) (Cs' j)) := by
    exact disj_lemma n Cs_as_S2 pdCs

  have pdDs': ∀ (i j : Fin n), (i≠j → Disjoint (Ds' i) (Ds' j)) := by
    exact disj_lemma n Ds_as_S2 pdDs

  have coverAs' : ⋃ i, As' i = E' := cover_lemma m As_as_S2 ⟨E, esubs2⟩ coverAs
  have coverBs'' : ⋃ i, Bs' i = S2' := cover_lemma m Bs_as_S2 ⟨S2, by simp⟩ coverBs
  have coverBs' : ⋃ i, Bs' i = B3min := by
    simp [S2'] at coverBs''
    rwa [←b3min_is_trunc_cone_s2] at coverBs''
  have coverCs' : ⋃ i, Cs' i = F' := cover_lemma n Cs_as_S2 ⟨F, fsubs2⟩ coverCs
  have coverDs'' : ⋃ i, Ds' i = S2' := cover_lemma n Ds_as_S2 ⟨S2, by simp⟩ coverDs
  have coverDs' : ⋃ i, Ds' i = B3min := by
    simp [S2'] at coverDs''
    rwa [←b3min_is_trunc_cone_s2] at coverDs''

  -- Our original maps still work
  let gAB_lambdas := fun k : Fin m ↦ fun x : R3 ↦ (gAB k) • x
  let gCD_lambdas := fun k : Fin n ↦ fun x : R3 ↦ (gCD k) • x
  let AB'map : ∀ (i : Fin m), (fun (x : R3) ↦ (gAB i) • x) '' As' i = Bs' i :=
    map_lemma m gAB As_as_S2 Bs_as_S2 ABmap
  let CD'map : ∀ (i : Fin n), (fun (x : R3) ↦ (gCD i) • x) '' Cs' i = Ds' i :=
    map_lemma n gCD Cs_as_S2 Ds_as_S2 CDmap

  let equiE'S2': Equidecomposible SO3 E' B3min :=
    ⟨m, As', Bs', pdAs', pdBs', coverAs', coverBs', gAB, AB'map⟩
  let equiF'S2': Equidecomposible SO3 F' B3min :=
    ⟨n, Cs', Ds', pdCs', pdDs', coverCs', coverDs', gCD, CD'map⟩

  have b3min_nonempty: Set.Nonempty B3min := by
    let hp: R3 := !₂[0, 0, 1]
    have has_mem : hp ∈ B3min  := by
      have nomem: hp ∉ ({origin}: Set R3) := by
        have lem: hp ≠ origin := by
          apply ne_of_apply_ne (fun v : R3 => v 2)
          simp [hp, origin]
        simp [lem]
      have mem: hp ∈ B3 := by
        apply Metric.mem_closedBall.mpr
        simp [hp, dist_eq_norm]
        rw [EuclideanSpace.norm_eq]
        rw [Fin.sum_univ_three]
        simp
      exact ⟨mem, nomem⟩
    use hp

  have e'sub_b3min: E' ⊆ B3min := by
    simp [E']
    exact trunc_cone_sub_ball ⟨E, esubs2⟩

  have f'sub_b3min: F' ⊆ B3min := by
    simp [F']
    exact trunc_cone_sub_ball ⟨F, fsubs2⟩

  have disE'F': Disjoint E' F' := by
    apply Set.disjoint_iff.mpr
    intro x ⟨xini, xinj⟩
    simp
    have badi: normed x ∈ E := by
      exact (trunc_cone_lemma ⟨E, esubs2⟩ x) xini
    have badj: normed x ∈ F := by
      exact (trunc_cone_lemma  ⟨F, fsubs2⟩ x) xinj
    exact (Set.disjoint_iff.mp disjef ) ⟨badi, badj⟩

  exact ⟨b3min_nonempty, E', F', e'sub_b3min, f'sub_b3min, disE'F', equiE'S2', equiF'S2'⟩

/-- Finally we show that we can absorb the origin. -/
theorem banach_tarski_paradox_B3 : Paradoxical G3 B3 := by

  have pso3b3m : Paradoxical SO3_in_G3 B3min := by
    have that : _ :=
      paradoxical_preserved_by_iso B3min SO3_embed_G3 (Equiv.refl R3) SO3_G3_action_equiv
        banach_tarski_paradox_B3_minus_origin
    simp at that
    exact that

  have pg3b3m : Paradoxical G3 B3min :=
    paradoxical_of_supergroup_of_paradoxical G3 SO3_in_G3 B3min pso3b3m

  have countbad: Countable (Bad skew_rot {origin})  := countable_bad_skew_rot

  have orbit_containment: (∀r:ℝ, (orbit (skew_rot r) {origin} ⊆ B3 )) := srot_containment

  have equi : Equidecomposible G3 B3 B3min := by
    exact absorption_lemma_3 G3 B3 {origin} ⟨skew_rot, countbad, orbit_containment⟩

  exact paradoxical_of_equidecomposible_of_paradoxical G3 B3min B3 pg3b3m
    (equidecomposibility_symm equi)
end TilleyBT

namespace CubePacking
open OMA.S_mo_408024 Set

abbrev Space := EuclideanSpace ℝ (Fin 3)

lemma diff_mem (P : FinitelyAdditiveIsoProb) {A B : Set Space}
    (ha : A ∈ P.domain) (hb : B ∈ P.domain) : A \ B ∈ P.domain := by
  have eq : A \ B = unitCube \ ((unitCube \ A) ∪ B) := by
    ext x
    simp only [mem_sdiff, mem_union]
    have h : x ∈ A → x ∈ unitCube := fun h => P.subset_cube A ha h
    tauto
  rw [eq]
  exact P.sdiff_mem _ (P.union_mem _ (P.sdiff_mem _ ha) _ hb)

lemma val_mono (P : FinitelyAdditiveIsoProb) {A B : Set Space}
    (ha : A ∈ P.domain) (hb : B ∈ P.domain) (h : A ⊆ B) : P.val A ≤ P.val B := by
  have hd := diff_mem P hb ha
  have eq : A ∪ (B \ A) = B := by ext x; have : x ∈ A → x ∈ B := fun ha => h ha; simp only [mem_union, mem_sdiff]; tauto
  have add := P.add_disjoint _ ha _ hd (Set.disjoint_sdiff_right)
  rw [eq] at add
  linarith [P.nonneg _ hd]

lemma null_union (P : FinitelyAdditiveIsoProb) {A B : Set Space}
    (ha : A ∈ P.domain) (hb : B ∈ P.domain) (va : P.val A = 0) (vb : P.val B = 0) :
    P.val (A ∪ B) = 0 := by
  have hd := diff_mem P hb ha
  have le := val_mono P hd hb Set.sdiff_subset
  have eq : A ∪ (B \ A) = A ∪ B := by ext x; simp only [mem_union, mem_sdiff]; tauto
  have add := P.add_disjoint _ ha _ hd Set.disjoint_sdiff_right
  rw [eq] at add
  linarith [P.nonneg _ hd]

lemma null_cover (P : FinitelyAdditiveIsoProb) {I : Type*} (s : Finset I) (A : I → Set Space)
    (h : ∀ i ∈ s, A i ∈ P.domain ∧ P.val (A i) = 0) :
    (⋃ i ∈ s, A i) ∈ P.domain ∧ P.val (⋃ i ∈ s, A i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro P.empty_mem P.val_empty
  | @insert a s _ ih =>
    obtain ⟨ha, va⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨hs, vs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa using And.intro (P.union_mem _ ha _ hs) (null_union P ha hs va vs)

lemma grid_index (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : 0 ≤ x) (hle : x ≤ d) :
    ∃ k : Fin d, (k.val : ℝ) ≤ x ∧ x ≤ (k.val : ℝ) + 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : 0 < d ∧ x ≤ d
    · obtain ⟨i, hi⟩ := ih h.1 h.2
      exact ⟨i.castSucc, hi⟩
    · refine ⟨Fin.last d, ?_, ?_⟩
      · change (d : ℝ) ≤ x
        by_cases zero : d = 0
        · simpa [zero] using hx
        · have := not_and.mp h (Nat.pos_of_ne_zero zero)
          linarith
      · exact_mod_cast hle

def gridCube (d : ℕ) : Set Space := {x | ∀ j, 0 ≤ x j ∧ x j ≤ (d : ℝ)⁻¹}

lemma grid_positive (P : FinitelyAdditiveIsoProb) (d : ℕ) (hd : 0 < d)
    (hc : gridCube d ∈ P.domain) : 0 < P.val (gridCube d) := by
  classical
  by_contra! no
  have vz := le_antisymm no (P.nonneg _ hc)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let I := Fin 3 → Fin d
  let v (k : I) : Space := WithLp.toLp 2 (fun j => ((k j).val : ℝ) / d)
  let t (k : I) := IsometryEquiv.addLeft (v k)
  have tc (k : I) (x : Space) (j : Fin 3) : t k x j = ((k j).val : ℝ) / d + x j := rfl
  have fits (k : I) : t k '' gridCube d ⊆ unitCube := by
    rintro _ ⟨y, hy, rfl⟩ j
    rw [tc]
    have hs := hy j
    have hk : ((k j).val : ℝ) + 1 ≤ d := by exact_mod_cast (k j).isLt
    constructor
    · exact add_nonneg (by positivity) hs.1
    · have en : ((k j).val : ℝ) / d + (d : ℝ)⁻¹ ≤ 1 := by
        rw [← one_div, ← add_div, div_le_one hd']
        exact hk
      linarith [hs.2]
  have cover : (⋃ k ∈ (Finset.univ : Finset I), t k '' gridCube d) = unitCube := by
    simp only [Finset.mem_univ, iUnion_true]
    apply Subset.antisymm (iUnion_subset fits)
    intro x hx
    have hi (j : Fin 3) := grid_index d hd ((d : ℝ) * x j)
      (mul_nonneg hd'.le (hx j).1) (by simpa using mul_le_mul_of_nonneg_left (hx j).2 hd'.le)
    choose k hk using hi
    apply mem_iUnion.mpr
    refine ⟨k, x - v k, ?_, ?_⟩
    · intro j
      change 0 ≤ x j - ((k j).val : ℝ) / d ∧ x j - ((k j).val : ℝ) / d ≤ (d : ℝ)⁻¹
      obtain ⟨lo, up⟩ := hk j
      constructor
      · exact sub_nonneg.mpr ((div_le_iff₀ hd').mpr (by linarith))
      · have e : x j ≤ ((k j).val + 1 : ℝ) / d := (le_div_iff₀ hd').mpr (by linarith)
        rw [add_div, one_div] at e
        linarith
    · change v k + (x - v k) = x
      abel
  have hn := (null_cover P Finset.univ (fun k : I => t k '' gridCube d)
    (fun k _ => ⟨P.iso_mem _ _ hc (fits k), (P.iso_val _ _ hc (fits k)).trans vz⟩)).2
  rw [cover, P.val_cube] at hn
  norm_num at hn


noncomputable def scaledIso (r : ℝ) (hr : r ≠ 0) (f : Space ≃ᵢ Space) : Space ≃ᵢ Space where
  toEquiv :=
    let e := (LinearEquiv.smulOfNeZero ℝ Space r hr).toEquiv
    (e.symm.trans f.toEquiv).trans e
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (r • f (r⁻¹ • x)) (r • f (r⁻¹ • y)) = dist x y
    rw [dist_smul₀, f.dist_eq, dist_smul₀, norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr), one_mul]

lemma scaledIso_apply (r : ℝ) (hr : r ≠ 0) (f : Space ≃ᵢ Space) (x : Space) :
    scaledIso r hr f (r • x) = r • f x := by
  change r • f (r⁻¹ • r • x) = r • f x
  rw [inv_smul_smul₀ hr]

lemma grid_image (d : ℕ) (hd : 0 < d) :
    (fun x : Space => (d : ℝ)⁻¹ • x) '' unitCube = gridCube d := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    change 0 ≤ (d : ℝ)⁻¹ * y j ∧ (d : ℝ)⁻¹ * y j ≤ (d : ℝ)⁻¹
    exact ⟨mul_nonneg (by positivity) (hy j).1, by simpa using mul_le_mul_of_nonneg_left (hy j).2 (inv_nonneg.mpr hp.le)⟩
  · intro hx
    refine ⟨(d : ℝ) • x, ?_, inv_smul_smul₀ hp.ne' x⟩
    intro j
    change 0 ≤ (d : ℝ) * x j ∧ (d : ℝ) * x j ≤ 1
    exact ⟨mul_nonneg hp.le (hx j).1, by simpa [hp.ne'] using mul_le_mul_of_nonneg_left (hx j).2 hp.le⟩

theorem rescale (d : ℕ) (hd : 0 < d) (P : FinitelyAdditiveIsoProb)
    (hc : gridCube d ∈ P.domain) :
    ∃ Q : FinitelyAdditiveIsoProb, ∀ A ⊆ unitCube,
      (fun x : Space => (d : ℝ)⁻¹ • x) '' A ∈ P.domain → A ∈ Q.domain := by
  let r := (d : ℝ)⁻¹
  let s : Space → Space := (fun x => r • x)
  have hn : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr : r ≠ 0 := inv_ne_zero hn.ne'
  have hinj : Function.Injective s := (LinearEquiv.smulOfNeZero ℝ Space r hr).injective
  have hu : s '' unitCube = gridCube d := grid_image d hd
  have pos := grid_positive P d hd hc
  have sU {A : Set Space} (ha : A ⊆ unitCube) : s '' A ⊆ unitCube :=
    (Set.image_mono ha).trans (hu ▸ P.subset_cube _ hc)
  have conj (f : Space ≃ᵢ Space) (A : Set Space) :
      scaledIso r hr f '' (s '' A) = s '' (f '' A) := by
    simp only [Set.image_image]
    congr 1
    funext x
    exact scaledIso_apply r hr f x
  let Q : FinitelyAdditiveIsoProb := {
    domain := {A | A ⊆ unitCube ∧ s '' A ∈ P.domain}
    subset_cube := fun _ ha => ha.1
    empty_mem := ⟨empty_subset _, by simpa using P.empty_mem⟩
    cube_mem := ⟨Subset.rfl, hu.symm ▸ hc⟩
    sdiff_mem := fun A ha => ⟨sdiff_subset, by
      rw [image_sdiff hinj, hu]
      exact diff_mem P hc ha.2⟩
    union_mem := fun A ha B hb => ⟨union_subset ha.1 hb.1, by
      rw [image_union]
      exact P.union_mem _ ha.2 _ hb.2⟩
    val := fun A => P.val (s '' A) / P.val (gridCube d)
    nonneg := fun A ha => div_nonneg (P.nonneg _ ha.2) pos.le
    val_empty := by simp [P.val_empty]
    val_cube := by rw [hu]; exact div_self pos.ne'
    add_disjoint := fun A ha B hb dis => by
      rw [image_union, P.add_disjoint _ ha.2 _ hb.2 (disjoint_image_of_injective hinj dis), add_div]
    iso_mem := fun f A ha hA => ⟨hA, by
      rw [← conj]
      exact P.iso_mem _ _ ha.2 (by rw [conj]; exact sU hA)⟩
    iso_val := fun f A ha hA => by
      rw [← conj, P.iso_val _ _ ha.2 (by rw [conj]; exact sU hA)] }
  exact ⟨Q, fun _ ha h => ⟨ha, h⟩⟩

end CubePacking

namespace CubePacking
open OMA.S_mo_408024 Set

def ballOne : Set Space := Metric.closedBall 0 1
noncomputable def center : Space := WithLp.toLp 2 (fun _ : Fin 3 => (1:ℝ)/2)
noncomputable def place (x : Space) := center + (1/2 : ℝ) • x

lemma place_injective : Function.Injective place := by
  intro a b h
  have e : (1/2 : ℝ) • a = (1/2 : ℝ) • b := add_left_cancel h
  exact (LinearEquiv.smulOfNeZero ℝ Space (1/2) (by norm_num)).injective e

lemma placed_fits : place '' ballOne ⊆ unitCube := by
  rintro _ ⟨x, hx, rfl⟩ j
  have normle : ‖x‖ ≤ 1 := by simpa [ballOne] using hx
  have hi := PiLp.norm_apply_le x j
  rw [Real.norm_eq_abs] at hi
  obtain ⟨lo, up⟩ := abs_le.mp (hi.trans normle)
  change 0 ≤ 1/2 + 1/2*x j ∧ 1/2 + 1/2*x j ≤ 1
  constructor <;> linarith

lemma ball_contains_grid : IsometryEquiv.addLeft center '' gridCube 4 ⊆ place '' ballOne := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(2 : ℝ) • x, ?_, ?_⟩
  · have small (j : Fin 3) : (x j)^2 ≤ (1/4 : ℝ)^2 := by
      have b := hx j
      norm_num at b
      exact pow_le_pow_left₀ b.1 b.2 2
    have e := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at e
    change dist ((2 : ℝ) • x) 0 ≤ 1
    rw [dist_zero_right, norm_smul]
    norm_num
    nlinarith [small 0, small 1, small 2]
  · change center + (1/2 : ℝ) • (2 : ℝ) • x = center + x
    rw [smul_smul]
    norm_num

lemma place_congr (g : Space ≃ᵢ Space) :
    ∃ f : Space ≃ᵢ Space, ∀ x, f (place x) = place (g x) := by
  let a := IsometryEquiv.addLeft center
  refine ⟨(a.symm.trans (scaledIso (1/2) (by norm_num) g)).trans a, ?_⟩
  intro x
  change a (scaledIso (1/2) _ g (a.symm (a ((1/2 : ℝ) • x)))) = a ((1/2 : ℝ) • g x)
  rw [a.symm_apply_apply, scaledIso_apply]

lemma add_pieces (P : FinitelyAdditiveIsoProb) {I : Type*} (s : Finset I) (A : I → Set Space)
    (h : ∀ i ∈ s, A i ∈ P.domain)
    (sep : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (⋃ i ∈ s, A i) ∈ P.domain ∧ P.val (⋃ i ∈ s, A i) = ∑ i ∈ s, P.val (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro P.empty_mem P.val_empty
  | @insert a s fresh ih =>
    have ha := h a (Finset.mem_insert_self _ _)
    obtain ⟨hs, vs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have dis : Disjoint (A a) (⋃ i ∈ s, A i) := disjoint_iUnion₂_right.mpr (fun i hi => sep _ _ (by rintro rfl; contradiction))
    have va := P.add_disjoint _ ha _ hs dis
    rw [vs] at va
    simpa [fresh] using And.intro (P.union_mem _ ha _ hs) va

lemma placed_decomp (P : FinitelyAdditiveIsoProb) {D : Set Space} (n : ℕ)
    (A B : Fin n → Set Space) (g : Fin n → Space ≃ᵢ Space)
    (da : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (db : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ca : (⋃ i, A i) = D) (cb : (⋃ i, B i) = ballOne)
    (moves : ∀ i, g i '' A i = B i) (mem : ∀ i, place '' A i ∈ P.domain) :
    place '' D ∈ P.domain ∧ place '' ballOne ∈ P.domain ∧ P.val (place '' D) = P.val (place '' ballOne) := by
  have each (i : Fin n) : place '' B i ∈ P.domain ∧ P.val (place '' B i) = P.val (place '' A i) := by
    obtain ⟨f, hf⟩ := place_congr (g i)
    have eq : f '' (place '' A i) = place '' B i := by
      rw [← moves, image_image, image_image]
      simp only [hf]
    have fits : f '' (place '' A i) ⊆ unitCube := by
      rw [eq]
      apply Subset.trans _ placed_fits
      exact image_mono (cb ▸ subset_iUnion B i)
    exact ⟨eq ▸ P.iso_mem _ _ (mem i) fits, eq ▸ P.iso_val _ _ (mem i) fits⟩
  have fa := add_pieces P Finset.univ (fun i => place '' A i) (fun i _ => mem i)
    (fun i j h => disjoint_image_of_injective place_injective (da i j h))
  have fb := add_pieces P Finset.univ (fun i => place '' B i) (fun i _ => (each i).1)
    (fun i j h => disjoint_image_of_injective place_injective (db i j h))
  simp only [Finset.mem_univ, iUnion_true, ← image_iUnion, ca, cb] at fa fb
  refine ⟨fa.1, fb.1, fa.2.trans (Eq.trans ?_ fb.2.symm)⟩
  exact Finset.sum_congr rfl (fun i _ => (each i).2.symm)

def BallDecomp (D : Set Space) : Prop :=
  ∃ (n : ℕ) (A B : Fin n → Set Space),
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (⋃ i, A i) = D ∧ (⋃ i, B i) = ballOne ∧ ∃ g : Fin n → Space ≃ᵢ Space, ∀ i, g i '' A i = B i

theorem finite_obstruction (C D : Set Space) (csub : C ⊆ ballOne) (dsub : D ⊆ ballOne)
    (sep : Disjoint C D) (one : BallDecomp C) (two : BallDecomp D) :
    ∃ (n : ℕ) (A : Fin n → Set Space), (∀ i, A i ⊆ unitCube) ∧
      ∀ P : FinitelyAdditiveIsoProb, ¬ ∀ i, A i ∈ P.domain := by
  classical
  obtain ⟨m, A, B, da, db, ca, cb, g, moves⟩ := one
  obtain ⟨n, U, V, du, dv, cu, cv, h, moves'⟩ := two
  let s := insert (gridCube 4) ((Finset.univ.image (fun i => place '' A i)) ∪
    (Finset.univ.image (fun i => place '' U i)))
  let e := Fintype.equivFin s
  refine ⟨_, fun i => (e.symm i).val, ?_, ?_⟩
  · intro i
    change (e.symm i).val ⊆ unitCube
    have hcases := (e.symm i).property
    change (e.symm i).val ∈ insert _ (_ ∪ _) at hcases
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hcases
    rcases hcases with eq | ⟨j, eq⟩ | ⟨j, eq⟩
    · rw [eq]
      intro x hx j
      have lim := hx j
      norm_num at lim
      exact ⟨lim.1, by linarith [lim.2]⟩
    · rw [← eq]
      exact (image_mono ((subset_iUnion A j).trans (ca ▸ csub))).trans placed_fits
    · rw [← eq]
      exact (image_mono ((subset_iUnion U j).trans (cu ▸ dsub))).trans placed_fits
  · intro P allmem
    have mem (Z : Set Space) (hz : Z ∈ s) : Z ∈ P.domain := by
      simpa using allmem (e ⟨Z, hz⟩)
    have ha (i : Fin m) : place '' A i ∈ P.domain := mem _ (by simp [s])
    have hu (i : Fin n) : place '' U i ∈ P.domain := mem _ (by simp [s])
    obtain ⟨hc, hb, vc⟩ := placed_decomp P m A B g da db ca cb moves ha
    obtain ⟨hd, _, vd⟩ := placed_decomp P n U V h du dv cu cv moves' hu
    have hinter := P.union_mem _ hc _ hd
    have hsubset : place '' C ∪ place '' D ⊆ place '' ballOne := union_subset (image_mono csub) (image_mono dsub)
    have bound := val_mono P hinter hb hsubset
    have add := P.add_disjoint _ hc _ hd (disjoint_image_of_injective place_injective sep)
    have zero : P.val (place '' ballOne) ≤ 0 := by linarith
    have hh : gridCube 4 ∈ P.domain := mem _ (by simp [s])
    have pos := grid_positive P 4 (by decide) hh
    let t := IsometryEquiv.addLeft center
    have sub : t '' gridCube 4 ⊆ place '' ballOne := ball_contains_grid
    have fit := sub.trans placed_fits
    have le := val_mono P (P.iso_mem t _ hh fit) hb sub
    rw [P.iso_val t _ hh fit] at le
    linarith

end CubePacking

namespace CubePacking.Encoding

open OMA.S_mo_408024 Set

private lemma inter_mem (P : FinitelyAdditiveIsoProb) {A B}
    (ha : A ∈ P.domain) (hb : B ∈ P.domain) : A ∩ B ∈ P.domain := by
  have ea := P.subset_cube A ha
  have he : A ∩ B = unitCube \ ((unitCube \ A) ∪ (unitCube \ B)) := by
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_union]
    have forward : x ∈ A → x ∈ unitCube := fun h => ea h
    tauto
  rw [he]
  exact P.sdiff_mem _ (P.union_mem _ (P.sdiff_mem _ ha) _ (P.sdiff_mem _ hb))

private lemma unshift (P : FinitelyAdditiveIsoProb)
    (t : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) {A}
    (ha : t '' A ∈ P.domain) (hu : A ⊆ unitCube) : A ∈ P.domain := by
  have eq : t.symm '' (t '' A) = A := by
    ext x
    simp
  have hsub : t.symm '' (t '' A) ⊆ unitCube := by rwa [eq]
  simpa only [eq] using P.iso_mem t.symm _ ha hsub

/-- The classical finite-family obstruction coming from a paradoxical decomposition. -/
def H1 : Prop :=
  ∃ n : ℕ, ∃ A : Fin n → Set (EuclideanSpace ℝ (Fin 3)),
    (∀ i, A i ⊆ unitCube) ∧ ∀ P : FinitelyAdditiveIsoProb, ¬ ∀ i, A i ∈ P.domain

/-- Restrict to a measurable corner grid cube, dilate back, and normalize. -/
def H2 : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (P : FinitelyAdditiveIsoProb),
    {x : EuclideanSpace ℝ (Fin 3) | ∀ j, 0 ≤ x j ∧ x j ≤ (d : ℝ)⁻¹} ∈ P.domain →
    ∃ Q : FinitelyAdditiveIsoProb, ∀ A ⊆ unitCube,
      (fun x : EuclideanSpace ℝ (Fin 3) => (d : ℝ)⁻¹ • x) '' A ∈ P.domain → A ∈ Q.domain

theorem encode : H1 → H2 → ∃ X : Set Space, X ⊆ unitCube ∧ ∀ P : FinitelyAdditiveIsoProb, X ∉ P.domain := by
  classical
  rintro ⟨n, A, hA, hbad⟩ pullback
  let d := 4 * (n + 2)
  let r : ℝ := (d : ℝ)⁻¹
  have hd : 0 < d := by dsimp [d]; omega
  have hr : 0 < r := by dsimp [r]; positivity
  have hwidth : (4 * ((n : ℝ) + 2)) * r = 1 := by
    dsimp [r, d]
    push_cast
    field_simp
  let C := {x : EuclideanSpace ℝ (Fin 3) | ∀ j, 0 ≤ x j ∧ x j ≤ r}
  let t (k : ℕ) := IsometryEquiv.addLeft
    (WithLp.toLp 2 (fun _ : Fin 3 => 2 * (k : ℝ) * r) : EuclideanSpace ℝ (Fin 3))
  have tc (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
      t k x j = 2 * (k : ℝ) * r + x j := rfl
  let F (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
    if h : 0 < k ∧ k ≤ n then (fun x => r • x) '' A ⟨k-1, by omega⟩ else C
  have hF (k : ℕ) : F k ⊆ C := by
    dsimp only [F]
    split
    · rintro _ ⟨x, hx, rfl⟩ j
      have hh := hA _ hx j
      change 0 ≤ r * x j ∧ r * x j ≤ r
      exact ⟨mul_nonneg hr.le hh.1, by simpa using mul_le_mul_of_nonneg_left hh.2 hr.le⟩
    · exact Subset.rfl
  have first : F 0 = C := by simp [F]
  have last : F (n+1) = C := by simp [F]
  let X := {x : EuclideanSpace ℝ (Fin 3) | ∃ k ≤ n+1, x ∈ t k '' F k}
  have bounds {x} (hx : x ∈ X) (j : Fin 3) :
      0 ≤ x j ∧ x j ≤ 2 * ((n : ℝ)+1) * r + r := by
    obtain ⟨k, hk, y, hy, rfl⟩ := hx
    have hh := hF k hy j
    have hk' : (k : ℝ) ≤ n + 1 := by exact_mod_cast hk
    rw [tc]
    constructor
    · exact add_nonneg (by positivity) hh.1
    · nlinarith [mul_le_mul_of_nonneg_right hk' hr.le]
  have Xcube : X ⊆ unitCube := by
    intro x hx j
    obtain ⟨lo, hi⟩ := bounds hx j
    exact ⟨lo, by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hr.le]⟩
  refine ⟨X, Xcube, ?_⟩
  intro P hX
  have translated : t (n+1) '' X ⊆ unitCube := by
    rintro _ ⟨x, hx, rfl⟩ j
    obtain ⟨lo, hi⟩ := bounds hx j
    rw [tc]
    push_cast
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hr.le]
  have marker : X ∩ (t (n+1) '' X) = t (n+1) '' C := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      intro j
      have hh := (bounds hx j).2
      rw [tc] at hh
      push_cast at hh
      exact ⟨(bounds hy j).1, by linarith⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨n+1, le_rfl, y, last.symm ▸ hy, rfl⟩, y, ?_, rfl⟩
      refine ⟨0, by omega, y, first.symm ▸ hy, ?_⟩
      ext j
      simp [tc]
  have Ccube : C ⊆ unitCube := by
    intro x hx j
    exact ⟨(hx j).1, by nlinarith [(hx j).2, mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hr.le]⟩
  have hmarker := inter_mem P hX (P.iso_mem _ _ hX translated)
  rw [marker] at hmarker
  have hC := unshift P _ hmarker Ccube
  obtain ⟨Q, hQ⟩ := pullback d hd P hC
  apply hbad Q
  intro i
  apply hQ _ (hA i)
  let k := i.val + 1
  have hk : 0 < k ∧ k ≤ n := by dsimp [k]; omega
  have eqF : F k = (fun x => r • x) '' A i := by simp [F, hk, k]
  rw [← eqF]
  apply unshift P (t k) _ ((hF k).trans Ccube)
  have cellCube : t k '' C ⊆ unitCube := by
    rintro _ ⟨y, hy, rfl⟩ j
    have hh := hy j
    have kn : (k : ℝ) ≤ n := by exact_mod_cast hk.2
    rw [tc]
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) hr.le]
    · nlinarith [mul_le_mul_of_nonneg_right kn hr.le, mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hr.le]
  have cut : X ∩ (t k '' C) = t k '' F k := by
    ext x
    constructor
    · rintro ⟨⟨l, _, a, ha, rfl⟩, b, hb, hab⟩
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hab
      change t k b 0 = t l a 0 at hc
      simp only [tc] at hc
      have ha' := hF l ha 0
      have hb' := hb 0
      have same : k = l := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h | h
        · have gap : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
          nlinarith [mul_le_mul_of_nonneg_right gap hr.le]
        · have gap : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
          nlinarith [mul_le_mul_of_nonneg_right gap hr.le]
      subst l
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨k, by omega, a, ha, rfl⟩, a, hF k ha, rfl⟩
  rw [← cut]
  exact inter_mem P hX (P.iso_mem _ _ hC cellCube)

end CubePacking.Encoding

theorem OMA.solution : type_of% @OMA.S_mo_408024.main := by
  apply CubePacking.Encoding.encode
  · obtain ⟨_, C, D, csub, dsub, disjoint, one, two⟩ := TilleyBT.banach_tarski_paradox_B3
    exact CubePacking.finite_obstruction C D csub dsub disjoint one two
  · exact CubePacking.rescale

/-
License for the portions adapted from aetilley/banach-tarski:
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
