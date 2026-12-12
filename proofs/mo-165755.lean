import OMAStatements.S_mo_165755
import Mathlib

-- Problem: mo-165755
-- Upstream: https://mathoverflow.net/questions/165755
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_165755
open OMA.S_mo_165755
variable {K M N E : Type} {R : CommRingData K} (B : ModData R M) (C : ModData R N)
  {n : ℕ} (G : FinGrp n) (A : RightModAction B G) (p : CharData R G) (r : K)

abbrev mon : AddCommMonoid M where
  zero := B.zero
  add := B.add
  add_assoc := B.add_assoc
  zero_add := B.zero_add
  add_zero x := (B.add_comm _ _).trans (B.zero_add x)
  add_comm := B.add_comm
  nsmul := @nsmulRec M ⟨B.zero⟩ ⟨B.add⟩

lemma perm (e : Fin n ≃ Fin n) (f : Fin n → M) :
    msum B (fun i => f (e i)) = msum B f := by
  let _ := mon B
  have eq : ∀ {m : ℕ} (u : Fin m → M), msum B u = ∑ i, u i := by
    intro m
    induction m with
    | zero => intro u; simp only [msum, Finset.univ_eq_empty, Finset.sum_empty]; rfl
    | succ m ih => intro u; rw [msum, ih, Fin.sum_univ_castSucc]; rfl
  rw [eq, eq]
  exact Equiv.sum_comp e f

lemma cancel (x : M) (h : x = B.add x x) : x = B.zero := by
  have t := congrArg (B.add (B.neg x)) h
  rw [← B.add_assoc, B.add_comm (B.neg x), B.add_neg, B.zero_add] at t
  exact t.symm

lemma mapSum (F : M → N) (a : ∀ x y, F (B.add x y) = C.add (F x) (F y))
    (f : Fin n → M) : F (msum B f) = msum C (fun i => F (f i)) := by
  induction n with
  | zero =>
    rw [msum, msum]
    apply cancel
    simpa only [B.zero_add] using a B.zero B.zero
  | succ n ih => rw [msum, a, ih, msum]

lemma swap (a b : K) (x : M) :
    B.smul a (B.smul b x) = B.smul b (B.smul a x) := by
  rw [← B.smul_mul, R.mul_comm, B.smul_mul]

lemma scale (a : K) (f : Fin n → M) :
    B.smul a (msum B f) = msum B (fun i => B.smul a (f i)) :=
  mapSum B B _ (B.smul_add a) f

lemma constantSum (x : M) : msum B (fun _ : Fin n => x) = B.smul (natK R n) x := by
  induction n with
  | zero =>
    rw [msum, natK]
    symm
    apply cancel
    simpa only [R.zero_add] using B.add_smul R.zero R.zero x
  | succ n ih => rw [msum, ih, natK, B.add_smul, B.smul_one]

lemma weight (g i j : Fin n) (h : p.val j = R.mul (p.val i) (p.val g)) :
    p.val (G.inv i) = R.mul (p.val g) (p.val (G.inv j)) := by
  calc
    _ = R.mul (p.val (G.inv i)) (R.mul (p.val j) (p.val (G.inv j))) := by
      rw [← p.val_mul, G.mul_inv, p.val_one, R.mul_comm, R.one_mul]
    _ = _ := by
      rw [h, ← R.mul_assoc, ← R.mul_assoc, ← p.val_mul, G.inv_mul, p.val_one, R.one_mul]

lemma invariant (x : M) : IsCharInv A p (reynolds B G A p r x) := by
  intro g
  let e : Fin n ≃ Fin n :=
    ⟨fun i => G.mul i g, fun i => G.mul i (G.inv g),
      fun i => by simp only [G.mul_assoc, G.mul_inv, G.mul_one],
      fun i => by simp only [G.mul_assoc, G.inv_mul, G.mul_one]⟩
  unfold reynolds
  rw [A.act_smul, swap B (p.val g), mapSum B B (fun y => A.act y g) (fun u v => A.act_add u v g),
      scale B (p.val g), ← perm B e (fun i => B.smul (p.val g) (B.smul (p.val (G.inv i)) (A.act x i)))]
  congr 2
  funext i
  rw [A.act_smul, A.act_mul, weight G p g i (e i) (p.val_mul i g), B.smul_mul]
  rfl

lemma equivariant (x : M) (g : Fin n) :
    reynolds B G A p r (A.act x g) = B.smul (p.val g) (reynolds B G A p r x) := by
  let e : Fin n ≃ Fin n :=
    ⟨fun i => G.mul g i, fun i => G.mul (G.inv g) i,
      fun i => by simp only [← G.mul_assoc, G.inv_mul, G.one_mul],
      fun i => by simp only [← G.mul_assoc, G.mul_inv, G.one_mul]⟩
  unfold reynolds
  rw [swap B (p.val g), scale B (p.val g),
      ← perm B e (fun i => B.smul (p.val g) (B.smul (p.val (G.inv i)) (A.act x i)))]
  congr 2
  funext i
  rw [A.act_mul, weight G p g i (e i) ((p.val_mul g i).trans (R.mul_comm _ _)), B.smul_mul]
  rfl

lemma linearAdd (x y : M) : reynolds B G A p r (B.add x y) =
    B.add (reynolds B G A p r x) (reynolds B G A p r y) := by
  have aux : ∀ {m : ℕ} (f g : Fin m → M),
      msum B (fun i => B.add (f i) (g i)) = B.add (msum B f) (msum B g) := by
    intro m
    induction m with
    | zero => intro f g; simp only [msum, B.zero_add]
    | succ m ih =>
      intro f g
      simp only [msum, ih, B.add_assoc]
      rw [← B.add_assoc (msum B (fun i : Fin m => g i.castSucc)), B.add_comm _ (f (Fin.last m)), B.add_assoc]
  simp only [reynolds, A.act_add, B.smul_add, aux]

lemma linearScale (a : K) (x : M) : reynolds B G A p r (B.smul a x) =
    B.smul a (reynolds B G A p r x) := by
  unfold reynolds
  rw [swap B a, scale B a]
  simp only [A.act_smul, swap B a]

lemma absorb (h : R.mul r (natK R n) = R.one) (F : M → N)
    (a : ∀ x y, F (B.add x y) = C.add (F x) (F y))
    (s : ∀ c x, F (B.smul c x) = C.smul c (F x))
    (x : M) (e : ∀ g, F (A.act x g) = C.smul (p.val g) (F x)) :
    F (reynolds B G A p r x) = F x := by
  rw [reynolds, s, mapSum B C F a]
  simp only [s, e, ← C.smul_mul, ← p.val_mul, G.inv_mul, p.val_one, C.smul_one]
  rw [constantSum, ← C.smul_mul, h, C.smul_one]

lemma vanish (a b d : K) (h : R.mul d (R.add a (R.neg b)) = R.one)
    (x : M) (e : B.smul a x = B.smul b x) : x = B.zero := by
  have z : B.smul R.zero x = B.zero := by
    apply cancel
    simpa only [R.zero_add] using B.add_smul R.zero R.zero x
  have t : B.smul d B.zero = B.zero := by
    apply cancel
    simpa only [B.zero_add] using B.smul_add d B.zero B.zero
  calc
    x = B.smul (R.mul d (R.add a (R.neg b))) x := by rw [h, B.smul_one]
    _ = _ := by rw [B.smul_mul, B.add_smul, e, ← B.add_smul, R.add_neg, z, t]

lemma fixed (h : R.mul r (natK R n) = R.one) (x : M) (e : IsCharInv A p x) :
    reynolds B G A p r x = x :=
  absorb B B G A p r h id (fun _ _ => rfl) (fun _ _ => rfl) x e

lemma killed (half : K) (h : R.mul half (R.add R.one R.one) = R.one)
    (x : M) (g : Fin n) (s : p.val g = R.neg R.one) (e : A.act x g = x) :
    reynolds B G A p r x = B.zero := by
  have t := equivariant B G A p r x g
  rw [e, s] at t
  apply vanish B R.one (R.neg R.one) half
  · have u := congrArg (R.add R.one) (R.add_neg (R.neg R.one))
    rw [← R.add_assoc, R.add_neg, R.zero_add, R.add_comm _ R.zero, R.zero_add] at u
    rw [u, h]
  · rw [B.smul_one]
    exact t

variable (L : ModData R E) {k : ℕ}

def joinV (v : Fin k → E) (x : E) : Fin (k+1) → E := Fin.lastCases x v

lemma put (v : Fin k → E) (z : E) (i : Fin k) (x : E) :
    joinV (fun j => if j = i then x else v j) z =
    fun j => if j = i.castSucc then x else joinV v z j := by
  funext j
  cases j using Fin.lastCases <;> simp [joinV, Ne.symm (Fin.castSucc_ne_last i)]

lemma stabilize (T : (Fin k → E) → Fin k → E) (t : IsTensorial L k T) :
    IsTensorial L (k+1) (stabMap T) := by
  intro f hf
  have sub (z : E) : IsMultilinear L k (fun v => f (joinV (T v) z)) := by
    apply t (fun w => f (joinV w z))
    constructor
    · intro v i x y
      simp only [put]
      exact hf.1 _ _ _ _
    · intro v i a x
      simp only [put]
      exact hf.2 _ _ _ _
  have last (v : Fin (k+1) → E) (x : E) :
      stabMap T (fun j => if j = Fin.last k then x else v j) =
      fun j => if j = Fin.last k then x else stabMap T v j := by
    funext j
    cases j using Fin.lastCases <;> simp [stabMap]
  have first (v : Fin (k+1) → E) (i : Fin k) (x : E) :
      stabMap T (fun j => if j = i.castSucc then x else v j) =
      joinV (T (fun j => if j = i then x else v j.castSucc)) (v (Fin.last k)) := by
    funext j
    cases j using Fin.lastCases <;> simp [stabMap, joinV, Ne.symm (Fin.castSucc_ne_last i)]
  constructor
  · intro v i x y
    cases i using Fin.lastCases with
    | last => simp only [last]; exact hf.1 _ _ _ _
    | cast i => simp only [first]; exact (sub _).1 (fun j => v j.castSucc) i x y
  · intro v i a x
    cases i using Fin.lastCases with
    | last => simp only [last]; exact hf.2 _ _ _ _
    | cast i => simp only [first]; exact (sub _).2 (fun j => v j.castSucc) i a x

lemma splitTwo (half : K) (h : R.mul half (R.add R.one R.one) = R.one)
    (x : M) (A₂ : RightModAction B s2Grp) :
    B.add (reynolds B s2Grp A₂ (s2Sgn R) half x)
      (reynolds B s2Grp A₂ (s2Triv R) half x) = x := by
  let y := A₂.act x 1
  change B.add (B.smul half (B.add (B.add B.zero (B.smul R.one (A₂.act x s2Grp.one)))
    (B.smul (R.neg R.one) y))) (B.smul half (B.add (B.add B.zero
      (B.smul R.one (A₂.act x s2Grp.one))) (B.smul R.one y))) = x
  have z : B.smul R.zero y = B.zero := by
    apply cancel
    simpa only [R.zero_add] using B.add_smul R.zero R.zero y
  rw [← B.smul_add, B.zero_add, A₂.act_one, B.add_comm _ (B.smul R.one y),
    B.add_assoc, ← B.add_assoc (B.smul (R.neg R.one) y), ← B.add_smul,
    R.add_comm (R.neg R.one), R.add_neg, z, B.zero_add, ← B.add_smul, ← B.smul_mul, h, B.smul_one]

end OMA.Aux_mo_165755

open OMA.S_mo_165755 OMA.Aux_mo_165755

theorem OMA.solution : type_of% @OMA.S_mo_165755.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K E R L k
    refine ⟨fun _ a => a, fun _ _ a b f hf => b _ (a f hf), stabilize L, ?_⟩
    intro T U v
    funext j
    cases j using Fin.lastCases <;> simp [stabMap]
  · intro K M R B n G A p r h
    refine ⟨invariant B G A p r, fixed B G A p r h,
      fun x => fixed B G A p r h _ (invariant B G A p r x),
      linearAdd B G A p r, linearScale B G A p r, equivariant B G A p r, ?_⟩
    intro q g d hd x
    apply vanish B _ _ d hd
    rw [← equivariant, invariant B G A q r x g, linearScale]
  · intro K M₁ M₂ M₃ R B C n m G H A J p q r s half i D F hr _ hh fa fs ci fi
    have eq (y : M₂) := absorb B C G A p r hr (fun z => reynolds C H J q s (F z))
      (by intro x z; rw [fa, linearAdd]) (by intro a x; rw [fs, linearScale]) y
      (by intro g; rw [fi, equivariant, ci])
    refine ⟨eq, ?_⟩
    intro g hg x hx
    rw [eq]
    exact killed C H J q s half ((R.mul_comm _ _).trans hh) _ g hg hx
  · intro K R half h ne P Q f
    have e : (tensor2Action R).act f 1 = f := by
      funext a b
      exact R.mul_comm b a
    have u : Q f = f := by
      apply fixed
      · simpa only [natK, R.zero_add] using h
      · intro g
        change (tensor2Action R).act f g = (tensor2Mod R).smul R.one f
        rw [(tensor2Mod R).smul_one]
        fin_cases g
        · rfl
        · exact e
    refine ⟨killed _ _ _ _ _ half h f 1 rfl e, u, ?_, ?_, fun x => splitTwo _ half h x _⟩
    · rw [u]
      exact (R.one_mul R.one).trans_ne ne
    · intro x
      apply killed _ _ _ _ _ half h _ 1 rfl
      exact (invariant _ _ (tensor2Action R) (s2Triv R) half x 1).trans
        ((tensor2Mod R).smul_one _)
