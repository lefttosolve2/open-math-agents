import OMAStatements.S_mo_126036
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Nat.Find

/- Crux: For every type F with Field F, every I : FieldInvolution F,
every p : Poly F, and every n : Nat, if polyCoeff p n ≠ 0 and
∀ j : Nat, j < n → polyCoeff p j = 0, then
(∀ j : Nat, j < n + n → polyCoeff (polyMul p (polyMap I.σ p)) j = 0) ∧
polyCoeff (polyMul p (polyMap I.σ p)) (n + n) ≠ 0.
-/

open OMA.S_mo_126036
open scoped BigOperators

private theorem coeffAdd {F : Type} [Field F] (p q : Poly F) (n : Nat) :
    polyCoeff (polyAdd p q) n = polyCoeff p n + polyCoeff q n := by
  induction p generalizing q n with
  | nil => simp [polyAdd, polyCoeff]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b q => cases n <;> simp [polyAdd, polyCoeff, ih]

private theorem coeffSmul {F : Type} [Field F] (a : F) (p : Poly F) (n : Nat) :
    polyCoeff (polySmul a p) n = a * polyCoeff p n := by
  induction p generalizing n with
  | nil => simp [polySmul, polyCoeff]
  | cons b p ih => cases n <;> simp [polySmul, polyCoeff, ih]

private theorem coeffMap {F : Type} [Field F] (I : FieldInvolution F)
    (p : Poly F) (n : Nat) :
    polyCoeff (polyMap I.σ p) n = I.σ (polyCoeff p n) := by
  induction p generalizing n with
  | nil => simp [polyMap, polyCoeff, I.map_zero]
  | cons a p ih => cases n <;> simp [polyMap, polyCoeff, ih]

private theorem coeffMulBelow {F : Type} [Field F] (p q : Poly F) (a b n : Nat)
    (hp : ∀ j < a, polyCoeff p j = 0) (hq : ∀ j < b, polyCoeff q j = 0)
    (hn : n < a + b) : polyCoeff (polyMul p q) n = 0 := by
  induction p generalizing a n with
  | nil => simp [polyMul, polyCoeff]
  | cons x p ih =>
    rw [polyMul, coeffAdd, coeffSmul]
    cases a with
    | zero =>
      have hq' := hq n (by omega)
      rw [hq', mul_zero, zero_add]
      cases n with
      | zero => rfl
      | succ n =>
        change polyCoeff (polyMul p q) n = 0
        exact ih 0 n (by omega) (by omega)
    | succ a =>
      have hx : x = 0 := hp 0 (by omega)
      rw [hx, zero_mul, zero_add]
      cases n with
      | zero => rfl
      | succ n =>
        change polyCoeff (polyMul p q) n = 0
        exact ih a n (fun j hj => hp (j + 1) (by omega)) (by omega)

private theorem coeffMulAt {F : Type} [Field F] (p q : Poly F) (a b : Nat)
    (hp : ∀ j < a, polyCoeff p j = 0) (hq : ∀ j < b, polyCoeff q j = 0) :
    polyCoeff (polyMul p q) (a + b) = polyCoeff p a * polyCoeff q b := by
  induction p generalizing a with
  | nil => simp [polyMul, polyCoeff]
  | cons x p ih =>
    rw [polyMul, coeffAdd, coeffSmul]
    cases a with
    | zero =>
      rw [Nat.zero_add]
      have hz : polyCoeff (0 :: polyMul p q) b = 0 := by
        cases b with
        | zero => rfl
        | succ b =>
          change polyCoeff (polyMul p q) b = 0
          exact coeffMulBelow p q 0 (b + 1) b (by omega) hq (by omega)
      rw [hz, add_zero]
      rfl
    | succ a =>
      have hx : x = 0 := hp 0 (by omega)
      rw [hx, zero_mul, zero_add, Nat.succ_add]
      exact ih a (fun j hj => hp (j + 1) (by omega))

private theorem normCoeffs {F : Type} [Field F] (I : FieldInvolution F)
    (p : Poly F) (n : Nat) (hn : polyCoeff p n ≠ 0)
    (hp : ∀ j < n, polyCoeff p j = 0) :
    (∀ j < n + n, polyCoeff (polyMul p (polyMap I.σ p)) j = 0) ∧
    polyCoeff (polyMul p (polyMap I.σ p)) (n + n) ≠ 0 := by
  have hmap (j : Nat) (hj : j < n) : polyCoeff (polyMap I.σ p) j = 0 := by
    rw [coeffMap, hp j hj, I.map_zero]
  refine ⟨fun j hj => coeffMulBelow p _ n n j hp hmap hj, ?_⟩
  rw [coeffMulAt p _ n n hp hmap, coeffMap]
  apply mul_ne_zero hn
  intro hz
  apply hn
  rw [← I.invol (polyCoeff p n), hz, I.map_zero]

private theorem firstNonzero {F : Type} [Field F] (p : Poly F)
    (hp : ¬ polyEquiv p []) :
    ∃ n, polyCoeff p n ≠ 0 ∧ ∀ j < n, polyCoeff p j = 0 := by
  classical
  have hex : ∃ n, polyCoeff p n ≠ 0 := by
    by_contra habs
    exact hp (fun n => by simpa [polyCoeff] using not_ne_iff.mp (fun hn => habs ⟨n, hn⟩))
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_ne_iff.mp (Nat.find_min hex hj)⟩

private theorem coeffMulOne {F : Type} [Field F] (p : Poly F) (n : Nat) :
    polyCoeff (polyMul p [1]) n = polyCoeff p n := by
  induction p generalizing n with
  | nil => simp [polyMul]
  | cons a p ih =>
    rw [polyMul, coeffAdd, coeffSmul]
    cases n <;> simp [polyCoeff, ih]

private theorem coeffMulX {F : Type} [Field F] (p : Poly F) (n : Nat) :
    polyCoeff (polyMul [0, 1] p) (n + 1) = polyCoeff p n := by
  rw [polyMul, coeffAdd, coeffSmul, zero_mul, zero_add]
  change polyCoeff (polyMul [1] p) n = _
  rw [polyMul, coeffAdd, coeffSmul, one_mul, polyMul]
  have hz : polyCoeff ([0] : Poly F) n = 0 := by cases n <;> rfl
  rw [hz, add_zero]

private theorem coeffMulXZero {F : Type} [Field F] (p : Poly F) :
    polyCoeff (polyMul [0, 1] p) 0 = 0 := by
  rw [polyMul, coeffAdd, coeffSmul, zero_mul, zero_add]
  rfl

private theorem ratX {F : Type} [Field F] (I : FieldInvolution F) :
    IsRatInvariant I ([0, 1], [1]) ∧ ¬ IsRatNorm I ([0, 1], [1]) := by
  constructor
  · have hp : polyMap I.σ ([0, 1] : Poly F) = [0, 1] := by
      simp [polyMap, I.map_zero, I.map_one]
    have hq : polyMap I.σ ([1] : Poly F) = [1] := by simp [polyMap, I.map_one]
    simp only [IsRatInvariant, hp, hq]
    exact fun _ => rfl
  · rintro ⟨p, q, hp, hq, heq⟩
    obtain ⟨a, ha, hap⟩ := firstNonzero p hp
    obtain ⟨b, hb, hbq⟩ := firstNonzero q hq
    obtain ⟨hpBelow, hpAt⟩ := normCoeffs I p a ha hap
    obtain ⟨hqBelow, hqAt⟩ := normCoeffs I q b hb hbq
    change ∀ n, polyCoeff (polyMul [0, 1] (polyMul q (polyMap I.σ q))) n =
      polyCoeff (polyMul (polyMul p (polyMap I.σ p)) [1]) n at heq
    by_cases hab : a + a < b + b + 1
    · specialize heq (a + a)
      rw [coeffMulOne] at heq
      apply hpAt
      rw [← heq]
      cases h : a + a with
      | zero => exact coeffMulXZero _
      | succ n =>
        rw [coeffMulX]
        exact hqBelow n (by omega)
    · specialize heq (b + b + 1)
      rw [coeffMulX, coeffMulOne] at heq
      exact hqAt (heq.trans (hpBelow _ (by omega)))

private theorem listSum_eq_sum {L : Type} [AddMonoid L] (l : List L) :
    listSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listSum, List.sum_cons, ih]

private theorem listSumTranslate {Γ L : Type} [DecidableEq Γ] [AddCommMonoid L]
    (gΓ : FiniteGroup Γ) (σ : Γ) (f : Γ → L) :
    listSum (gΓ.elems.map (fun τ => f (gΓ.mul σ τ))) = listSum (gΓ.elems.map f) := by
  have cancel (τ : Γ) : gΓ.mul (gΓ.inv σ) (gΓ.mul σ τ) = τ := by
    rw [← gΓ.mul_assoc, gΓ.inv_mul_cancel, gΓ.one_mul]
  have hinj : Function.Injective (gΓ.mul σ) := by
    intro x y h
    rw [← cancel x, ← cancel y, h]
  have hperm : (gΓ.elems.map (gΓ.mul σ)).Perm gΓ.elems := by
    apply List.perm_of_nodup_nodup_toFinset_eq (gΓ.nodup_elems.map hinj) gΓ.nodup_elems
    ext x
    simp only [List.mem_toFinset, List.mem_map]
    refine ⟨fun _ => gΓ.mem_elems x, fun _ => ⟨gΓ.mul (gΓ.inv σ) x, gΓ.mem_elems _, ?_⟩⟩
    rw [← gΓ.mul_assoc, gΓ.mul_inv_cancel, gΓ.one_mul]
  simpa only [listSum_eq_sum, List.map_map, Function.comp_def] using (hperm.map f).sum_eq

private theorem listSumMap {Γ L : Type} [Add L] [Zero L]
    (l : List Γ) (f : Γ → L) (φ : L → L)
    (hzero : φ 0 = 0) (hadd : ∀ x y, φ (x + y) = φ x + φ y) :
    φ (listSum (l.map f)) = listSum (l.map (fun x => φ (f x))) := by
  induction l with
  | nil => exact hzero
  | cons x xs ih => simp only [List.map_cons, listSum, hadd, ih]

private theorem listSumAdd {Γ L : Type} [AddCommMonoid L]
    (l : List Γ) (f g : Γ → L) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => exact (zero_add 0).symm
  | cons x xs ih => simpa only [List.map_cons, listSum, ih] using
      add_add_add_comm (f x) (g x) (listSum (xs.map f)) (listSum (xs.map g))

private theorem additiveH90 {Γ L : Type} [DecidableEq Γ] [Field L]
    {gΓ : FiniteGroup Γ} (F : GaloisFieldAction Γ L gΓ) (θ : L)
    (hθ : listSum (gΓ.elems.map (fun τ => F.act τ θ)) = 1) :
    TrivialH1 (addGalAction F) := by
  intro c hc
  let s := listSum (gΓ.elems.map (fun τ => c τ * F.act τ θ))
  refine ⟨-s, fun σ => ?_⟩
  change c σ = -(-s) + F.act σ (-s)
  have hc' (σ τ : Γ) : c (gΓ.mul σ τ) = c σ + F.act σ (c τ) := hc σ τ
  have hs : s = c σ + F.act σ s := by
    calc
      s = listSum (gΓ.elems.map (fun τ => c (gΓ.mul σ τ) * F.act (gΓ.mul σ τ) θ)) :=
        (listSumTranslate gΓ σ _).symm
      _ = listSum (gΓ.elems.map (fun τ =>
              c σ * F.act (gΓ.mul σ τ) θ + F.act σ (c τ * F.act τ θ))) := by
        congr 1
        apply List.map_congr_left
        intro τ _
        rw [hc', add_mul, F.act_mul, F.act_mul_group]
      _ = c σ + F.act σ s := by
        rw [listSumAdd,
          ← listSumMap _ _ (c σ * ·) (mul_zero _) (mul_add _),
          ← listSumMap _ _ (F.act σ) (F.act_zero σ) (F.act_add σ),
          listSumTranslate gΓ σ (fun τ => F.act τ θ), hθ, mul_one]
  have hneg : F.act σ (-s) = -F.act σ s := by
    apply eq_neg_of_add_eq_zero_left
    rw [← F.act_add, neg_add_cancel, F.act_zero]
  rw [neg_neg, hneg]
  calc
    c σ = (c σ + F.act σ s) + -F.act σ s := by rw [add_assoc, add_neg_cancel, add_zero]
    _ = s + -F.act σ s := congrArg (fun x => x + -F.act σ s) hs.symm

private theorem invEqOfMulEqOne {Γ G : Type} {gΓ : FiniteGroup Γ}
    (A : GalAction Γ G gΓ) {x y : G} (h : A.mul x y = A.one) : A.inv x = y := by
  calc
    A.inv x = A.mul (A.inv x) A.one := (A.mul_one _).symm
    _ = A.mul (A.inv x) (A.mul x y) := by rw [h]
    _ = y := by rw [← A.mul_assoc, A.inv_mul_cancel, A.one_mul]

private theorem homOne {Γ G H : Type} {gΓ : FiniteGroup Γ}
    (A : GalAction Γ G gΓ) (B : GalAction Γ H gΓ) (f : G → H)
    (hf : ∀ x y, f (A.mul x y) = B.mul (f x) (f y)) : f A.one = B.one := by
  have h : B.mul (f A.one) (f A.one) = f A.one := by rw [← hf, A.one_mul]
  calc
    f A.one = B.mul (B.inv (f A.one)) (B.mul (f A.one) (f A.one)) := by
      rw [← B.mul_assoc, B.inv_mul_cancel, B.one_mul]
    _ = B.one := by rw [h, B.inv_mul_cancel]

private theorem homInv {Γ G H : Type} {gΓ : FiniteGroup Γ}
    (A : GalAction Γ G gΓ) (B : GalAction Γ H gΓ) (f : G → H)
    (hf : ∀ x y, f (A.mul x y) = B.mul (f x) (f y)) (x : G) :
    f (A.inv x) = B.inv (f x) := by
  symm
  apply invEqOfMulEqOne B
  rw [← hf, A.mul_inv_cancel, homOne A B f hf]

private theorem actionInv {Γ G : Type} {gΓ : FiniteGroup Γ}
    (A : GalAction Γ G gΓ) (σ : Γ) (x : G) :
    A.act σ (A.inv x) = A.inv (A.act σ x) :=
  homInv A A (A.act σ) (A.act_mul_elem σ) x

private theorem multiplicativeH90 {Γ L : Type} [DecidableEq Γ] [Field L]
    {gΓ : FiniteGroup Γ} (F : GaloisFieldAction Γ L gΓ)
    (c : Γ → { x : L // x ≠ 0 }) (hc : IsOneCocycle (unitGalAction F) c)
    (θ : L) (hθ : listSum (gΓ.elems.map (fun τ => (c τ).1 * F.act τ θ)) ≠ 0) :
    IsOneCoboundary (unitGalAction F) c := by
  let s := listSum (gΓ.elems.map (fun τ => (c τ).1 * F.act τ θ))
  let u : { x : L // x ≠ 0 } := ⟨s, hθ⟩
  refine ⟨(unitGalAction F).inv u, fun σ => Subtype.ext ?_⟩
  change (c σ).1 = (s⁻¹)⁻¹ * F.act σ (s⁻¹)
  have hs : s = (c σ).1 * F.act σ s := by
    calc
      s = listSum (gΓ.elems.map
            (fun τ => (c (gΓ.mul σ τ)).1 * F.act (gΓ.mul σ τ) θ)) :=
        (listSumTranslate gΓ σ _).symm
      _ = listSum (gΓ.elems.map (fun τ => (c σ).1 * F.act σ ((c τ).1 * F.act τ θ))) := by
        congr 1
        apply List.map_congr_left
        intro τ _
        have h : (c (gΓ.mul σ τ)).1 = (c σ).1 * F.act σ (c τ).1 :=
          congrArg Subtype.val (hc σ τ)
        rw [h, F.act_mul_group, F.act_mul, mul_assoc]
      _ = (c σ).1 * F.act σ s := by
        rw [← listSumMap _ _ ((c σ).1 * ·) (mul_zero _) (mul_add _),
          ← listSumMap _ _ (F.act σ) (F.act_zero σ) (F.act_add σ)]
  have hact : F.act σ (s⁻¹) = (F.act σ s)⁻¹ :=
    congrArg Subtype.val (actionInv (unitGalAction F) σ u)
  have hn : F.act σ s ≠ 0 := ((unitGalAction F).act σ u).2
  rw [inv_inv, hact]
  calc
    (c σ).1 = ((c σ).1 * F.act σ s) * (F.act σ s)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
    _ = s * (F.act σ s)⁻¹ := congrArg (fun x => x * (F.act σ s)⁻¹) hs.symm

private theorem trivialExtension {Γ N E Q : Type} {gΓ : FiniteGroup Γ}
    {AN : GalAction Γ N gΓ} {AE : GalAction Γ E gΓ} {AQ : GalAction Γ Q gΓ}
    (S : GalSES AN AE AQ) (hN : TrivialH1 AN) (hQ : TrivialH1 AQ) : TrivialH1 AE := by
  intro c hc
  have hQc : IsOneCocycle AQ (fun σ => S.proj (c σ)) := by
    intro σ τ
    dsimp
    rw [hc, S.proj_mul, S.proj_act]
  obtain ⟨q, hq⟩ := hQ _ hQc
  obtain ⟨b, hb⟩ := S.proj_surj q
  let d := fun σ => AE.mul (AE.mul b (c σ)) (AE.inv (AE.act σ b))
  have hd : IsOneCocycle AE d := by
    intro σ τ
    dsimp only [d]
    rw [hc, AE.act_mul_group, AE.act_mul_elem, AE.act_mul_elem, actionInv]
    simp only [AE.mul_assoc]
    rw [← AE.mul_assoc (AE.inv (AE.act σ b)), AE.inv_mul_cancel, AE.one_mul]
  have hker (σ : Γ) : S.proj (d σ) = AQ.one := by
    dsimp only [d]
    rw [S.proj_mul, S.proj_mul, homInv AE AQ S.proj S.proj_mul, S.proj_act, hb]
    have heq : S.proj (c σ) = AQ.mul (AQ.inv q) (AQ.act σ q) := hq σ
    rw [heq, ← AQ.mul_assoc q, AQ.mul_inv_cancel, AQ.one_mul, AQ.mul_inv_cancel]
  classical
  let e := fun σ => Classical.choose ((S.exact (d σ)).mp (hker σ))
  have he (σ : Γ) : S.incl (e σ) = d σ := Classical.choose_spec ((S.exact (d σ)).mp (hker σ))
  have hec : IsOneCocycle AN e := by
    intro σ τ
    apply S.incl_inj
    rw [he, S.incl_mul, S.incl_act, he, he]
    exact hd σ τ
  obtain ⟨a, ha⟩ := hN _ hec
  refine ⟨AE.mul (S.incl a) b, fun σ => ?_⟩
  have hd' : d σ = AE.mul (AE.inv (S.incl a)) (AE.act σ (S.incl a)) := by
    rw [← he, ha, S.incl_mul, homInv AN AE S.incl S.incl_mul, S.incl_act]
  have hinv : AE.inv (AE.mul (S.incl a) b) = AE.mul (AE.inv b) (AE.inv (S.incl a)) := by
    apply invEqOfMulEqOne AE
    rw [AE.mul_assoc, ← AE.mul_assoc b, AE.mul_inv_cancel, AE.one_mul, AE.mul_inv_cancel]
  calc
    c σ = AE.mul (AE.inv b) (AE.mul (d σ) (AE.act σ b)) := by
      dsimp only [d]
      rw [AE.mul_assoc, AE.inv_mul_cancel, AE.mul_one, ← AE.mul_assoc, AE.inv_mul_cancel,
        AE.one_mul]
    _ = AE.mul (AE.inv (AE.mul (S.incl a) b)) (AE.act σ (AE.mul (S.incl a) b)) := by
      rw [hd', hinv, AE.act_mul_elem]
      simp only [AE.mul_assoc]

private theorem trivialUnipotent {Γ L U : Type} [Field L]
    {gΓ : FiniteGroup Γ} {F : GaloisFieldAction Γ L gΓ} {AU : GalAction Γ U gΓ}
    (hadd : TrivialH1 (addGalAction F)) (hU : UnipotentFiltered L F AU) : TrivialH1 AU := by
  induction hU with
  | base A htriv => exact fun c _ => ⟨A.one, fun σ => (htriv (c σ)).trans (htriv _).symm⟩
  | step ses _ ih => exact trivialExtension ses ih hadd

private theorem centralRestriction (D : CentralExtensionDiagram)
    (h2 : ∀ z : D.H2XT, z = D.e2XT) (h1 : ∀ w : D.H1KtG, w = D.eKtG) :
    (∀ x : D.H1XG, ∃ y : D.H1XtG, D.piX y = x) ∧
    (∀ x : D.H1XG, D.resG x = D.eKG) := by
  have hsurj (x : D.H1XG) : ∃ y : D.H1XtG, D.piX y = x := D.exactX x (h2 (D.deltaX x))
  refine ⟨hsurj, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hsurj x
  rw [D.comm, h1 (D.restG y), D.piK_base]

private theorem vecDotSum {r : Nat} (u v : Fin r → Int) :
    vecDot u v = ∑ i, u i * v i := by
  induction r with
  | zero => simp [vecDot]
  | succ r ih => rw [vecDot, Fin.sum_univ_succ, ih]

private theorem linCombSum {m : Nat} (c a : Fin m → Int) :
    linComb c a = ∑ i, c i * a i := by
  induction m with
  | zero => simp [linComb]
  | succ m ih => rw [linComb, Fin.sum_univ_succ, ih]

private theorem dotAppendZero {r m : Nat} (u v : Fin r → Int) (t : Fin m → Int) :
    vecDot (Fin.append u (fun _ : Fin m => 0)) (Fin.append v t) = vecDot u v := by
  simp [vecDotSum, Fin.sum_univ_add]

private theorem linCombBasis {m : Nat} (c : Fin m → Int) (j : Fin m) :
    linComb c (fun i => if i = j then 1 else 0) = c j := by
  simp [linCombSum, mul_ite]

private theorem linCombScale {m : Nat} (c a : Fin m → Int) (k : Int) :
    linComb (fun i => k * c i) a = k * linComb c a := by
  simp [linCombSum, Finset.mul_sum, mul_assoc]

private theorem extendRootDatum (r m : Nat) (Ψ : RootDatum r m) :
    ∃ (Ψ' : RootDatum (r + m) m)
      (π : (Fin (r + m) → Int) → (Fin r → Int))
      (ι : (Fin m → Int) → (Fin (r + m) → Int)),
      (∀ v : Fin r → Int, ∃ w : Fin (r + m) → Int, π w = v) ∧
      (∀ t1 t2 : Fin m → Int, ι t1 = ι t2 → t1 = t2) ∧
      (∀ w : Fin (r + m) → Int, (∀ j : Fin r, π w j = 0) ↔
        ∃ t : Fin m → Int, ι t = w) ∧
      (∀ i : Fin m, π (Ψ'.coroots i) = Ψ.coroots i) ∧
      (∀ (i : Fin m) (t : Fin m → Int), vecDot (Ψ'.roots i) (ι t) = 0) ∧
      (∀ i j : Fin m, vecDot (Ψ'.roots i) (Ψ'.coroots j) =
        vecDot (Ψ.roots i) (Ψ.coroots j)) ∧
      IsSimplyConnectedCoroots Ψ'.coroots := by
  let roots := fun i => Fin.append (Ψ.roots i) (fun _ : Fin m => 0)
  let coroots := fun i => Fin.append (Ψ.coroots i) (fun j : Fin m => if i = j then 1 else 0)
  have hdot (i j : Fin m) : vecDot (roots i) (coroots j) = vecDot (Ψ.roots i) (Ψ.coroots j) :=
    dotAppendZero _ _ _
  let Ψ' : RootDatum (r + m) m := ⟨roots, coroots, fun i => (hdot i i).trans (Ψ.cartan_two i)⟩
  let proj := fun (w : Fin (r + m) → Int) (j : Fin r) => w (Fin.castAdd m j)
  let incl := fun (t : Fin m → Int) => Fin.append (fun _ : Fin r => 0) t
  refine ⟨Ψ', proj, incl, ?_, ?_, ?_, ?_, ?_, hdot, ?_⟩
  · intro v
    exact ⟨Fin.append v (fun _ => 0), funext (fun j => Fin.append_left _ _ j)⟩
  · intro t₁ t₂ h
    funext j
    simpa [incl] using congrFun h (Fin.natAdd r j)
  · intro w
    constructor
    · intro h
      refine ⟨fun j => w (Fin.natAdd r j), ?_⟩
      funext j
      refine Fin.addCases (motive := fun j => incl (fun k => w (Fin.natAdd r k)) j = w j)
        (fun i => ?_) (fun i => ?_) j
      · simpa [incl, proj] using (h i).symm
      · simp [incl]
    · rintro ⟨t, rfl⟩ j
      simp [proj, incl]
  · intro i
    funext j
    simp [proj, Ψ', coroots]
  · intro i t
    rw [show vecDot (Ψ'.roots i) (incl t) = vecDot (Ψ.roots i) (fun _ => 0) from
      dotAppendZero _ _ _]
    simp [vecDotSum]
  · intro v k hk h
    obtain ⟨c, hc⟩ := h
    let t := fun i : Fin m => v (Fin.natAdd r i)
    have hct : c = fun i => k * t i := by
      funext i
      have hi := hc (Fin.natAdd r i)
      change k * t i = linComb c (fun j => coroots j (Fin.natAdd r i)) at hi
      simpa [coroots, linCombBasis] using hi.symm
    refine ⟨t, fun j => mul_left_cancel₀ hk ?_⟩
    simpa only [hct, linCombScale] using hc j

theorem OMA.solution : type_of% @OMA.S_mo_126036.main := by
  refine ⟨?_, ⟨?_, ?_⟩, extendRootDatum, ?_⟩
  · intro Γ L _ _ gΓ F hθ
    obtain ⟨θ, hθ⟩ := hθ
    have hadd := additiveH90 F θ hθ
    refine ⟨hadd, ?_, ?_⟩
    · intro N E Q AN AE AQ ses hN hQ
      exact trivialExtension ses hN hQ
    · intro U AU hU
      exact trivialUnipotent hadd hU
  · intro Γ L _ _ gΓ F c hc hθ
    obtain ⟨θ, hθ⟩ := hθ
    exact multiplicativeH90 F c hc θ hθ
  · exact centralRestriction
  · intro F _ _ I
    exact ratX I
