import OMAStatements.S_mo_264451
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Tactic

open OMA.S_mo_264451

namespace OMA.P_mo_264451

variable {K V : Type} (R : CommRingHalf K) (E : InnerProdSpace R V)

abbrev scalarRing : CommRing K :=
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.left_distrib

abbrev vectorGroup : AddCommGroup V :=
  letI : Add V := ⟨E.add⟩
  letI : Neg V := ⟨E.neg⟩
  letI : Zero V := ⟨E.zero⟩
  { AddGroup.ofLeftAxioms E.add_assoc E.zero_add
      (fun a => (E.add_comm _ _).trans (E.add_neg a)) with add_comm := E.add_comm }

abbrev vectorModule : letI := scalarRing R; letI := vectorGroup R E; Module K V :=
  letI := scalarRing R
  letI := vectorGroup R E
  letI : SMul K V := ⟨E.smul⟩
  Module.ofMinimalAxioms E.smul_add E.add_smul E.smul_mul E.smul_one

theorem fixedNeg {a : K} (h : R.neg a = a) : a = R.zero := by
  letI := scalarRing R
  change -a = a at h
  change a = (0 : K)
  have hh : ((1 : K) + 1) * R.half = 1 := R.two_mul_half
  calc
    a = (((1 : K) + 1) * R.half) * a := by rw [hh, one_mul]
    _ = R.half * (a + a) := by ring
    _ = 0 := by
      have hz : a + a = -a + a := congrArg (· + a) h.symm
      rw [hz, neg_add_cancel, mul_zero]

theorem negNeg (a : K) : R.neg (R.neg a) = a :=
  letI := scalarRing R
  neg_neg a

theorem reflection (X : V) (hX : E.g X X = R.one) :
      reflect E X X = X ∧
      (∀ Y, IsPerp E X Y → reflect E X Y = E.neg Y) ∧
      (∀ u v, reflect E X (E.add u v) = E.add (reflect E X u) (reflect E X v)) ∧
      (∀ a v, reflect E X (E.smul a v) = E.smul a (reflect E X v)) ∧
      (∀ v, reflect E X (reflect E X v) = v) ∧
      (∀ u v, E.g (reflect E X u) (reflect E X v) = E.g u v) ∧
      (∀ v, reflect E X v = v ↔ v = E.smul (E.g v X) X) ∧
      (∀ v, reflect E X v = E.neg v ↔ IsPerp E X v) := by
  letI := scalarRing R
  letI := vectorGroup R E
  letI := vectorModule R E
  change E.g X X = (1 : K) at hX
  have hh : ((1 : K) + 1) * R.half = 1 := R.two_mul_half
  have f (v : V) : reflect E X v = (2 * E.g v X) • X - v := by
    change E.add (E.smul (R.mul (R.add R.one R.one) (E.g v X)) X) (E.neg v) = _
    rw [← one_add_one_eq_two]
    rfl
  have ga (u v w : V) : E.g (u + v) w = E.g u w + E.g v w := E.g_add_left u v w
  have gs (a : K) (u v : V) : E.g (a • u) v = a * E.g u v := E.g_smul_left a u v
  have gd (u v w : V) : E.g (u - v) w = E.g u w - E.g v w := by
    rw [sub_eq_add_neg, ga, ← neg_one_smul K v, gs, neg_one_mul, sub_eq_add_neg]
  have gf (u v : V) : E.g (reflect E X u) v = 2 * E.g u X * E.g X v - E.g u v := by
    rw [f, gd, gs]
  have gx (u : V) : E.g (reflect E X u) X = E.g u X := by rw [gf, hX]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f, hX, mul_one, two_smul]; abel
  · intro v hv
    change E.g v X = (0 : K) at hv
    change reflect E X v = -v
    rw [f, hv, mul_zero, zero_smul, zero_sub]
  · intro u v
    change reflect E X (u + v) = reflect E X u + reflect E X v
    simp only [f, ga, mul_add, add_smul]
    abel
  · intro a v
    change reflect E X (a • v) = a • reflect E X v
    rw [f, f, gs, smul_sub, ← mul_smul]
    have he : 2 * (a * E.g v X) = a * (2 * E.g v X) := by ring
    rw [he]
  · intro v
    rw [f (reflect E X v), gx, f]; abel
  · intro u v
    rw [gf, E.g_symm X (reflect E X v), gx, E.g_symm u (reflect E X v), gf, E.g_symm X u, E.g_symm v u]
    ring
  · intro v
    rw [f, sub_eq_iff_eq_add, ← two_smul K v, mul_smul]
    change (2 : K) • (E.g v X • X) = (2 : K) • v ↔ v = E.g v X • X
    have ht (w : V) : R.half • ((2 : K) • w) = w := by
      rw [← mul_smul, mul_comm, ← one_add_one_eq_two, hh, one_smul]
    exact ⟨fun h => (congrArg (R.half • ·) h).symm |> fun h' => by simpa only [ht] using h',
      fun h => congrArg ((2 : K) • ·) h.symm⟩
  · intro v
    change reflect E X v = -v ↔ E.g v X = (0 : K)
    constructor
    · intro h
      have he := gx v
      rw [h, ← neg_one_smul K v, gs, neg_one_mul] at he
      exact fixedNeg R he
    · intro h
      rw [f, h, mul_zero, zero_smul, zero_sub]

theorem sumZero {n : Nat} (f : Fin n → K) (h : ∀ i, f i = R.zero) :
    ksum R f = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ksum, ih (fun i => f i.castSucc) (fun i => h i.castSucc), R.zero_add, h]

theorem curvature (X : V) (hX : E.g X X = R.one) (Rm : AlgCurvature E)
    (hi : CurvInv (reflect E X) Rm) :
    (∀ a b c, IsPerp E X a → IsPerp E X b → IsPerp E X c →
      Rm.eval a b c X = R.zero ∧ Rm.eval a b X c = R.zero ∧
      Rm.eval a X b c = R.zero ∧ Rm.eval X a b c = R.zero) ∧
    (∀ (n : Nat) (e : Fin (n + 1) → V), e 0 = X →
      (∀ i : Fin n, IsPerp E X (e i.succ)) →
      ∀ Y, IsPerp E X Y → ricci e Rm X Y = R.zero) := by
  letI := scalarRing R
  obtain ⟨hx, hp, _⟩ := reflection R E X hX
  constructor
  · intro a b c ha hb hc
    refine ⟨fixedNeg R ?_, fixedNeg R ?_, fixedNeg R ?_, fixedNeg R ?_⟩
    · simpa only [hx, hp a ha, hp b hb, hp c hc, Rm.neg_1, Rm.neg_2, Rm.neg_3, negNeg] using hi a b c X
    · simpa only [hx, hp a ha, hp b hb, hp c hc, Rm.neg_1, Rm.neg_2, Rm.neg_4, negNeg] using hi a b X c
    · simpa only [hx, hp a ha, hp b hb, hp c hc, Rm.neg_1, Rm.neg_3, Rm.neg_4, negNeg] using hi a X b c
    · simpa only [hx, hp a ha, hp b hb, hp c hc, Rm.neg_2, Rm.neg_3, Rm.neg_4, negNeg] using hi X a b c
  · intro n e he hep y hy
    apply sumZero
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [he]
      exact fixedNeg R ((Rm.skew_12 X X y X).symm)
    · apply fixedNeg R
      simpa only [hx, hp y hy, hp (e j.succ) (hep j), Rm.neg_1, Rm.neg_3, Rm.neg_4, negNeg]
        using hi (e j.succ) X y (e j.succ)

theorem derivative (X : V) (hX : E.g X X = R.one) (D : CovCurvDeriv E)
    (hi : DerivInv (reflect E X) D) (a b c d e : V)
    (ha : IsPerp E X a) (hb : IsPerp E X b) (hc : IsPerp E X c)
    (hd : IsPerp E X d) (he : IsPerp E X e) :
    D.eval a b c d e = R.zero ∧ D.eval X b c d X = R.zero ∧ D.eval a b X X c = R.zero := by
  letI := scalarRing R
  obtain ⟨hx, hp, _⟩ := reflection R E X hX
  refine ⟨fixedNeg R ?_, fixedNeg R ?_, fixedNeg R ?_⟩
  · simpa only [hp a ha, hp b hb, hp c hc, hp d hd, hp e he, D.neg_1, D.neg_2,
      D.neg_3, D.neg_4, D.neg_5, negNeg] using hi a b c d e
  · simpa only [hx, hp b hb, hp c hc, hp d hd, D.neg_2, D.neg_3, D.neg_4, negNeg] using hi X b c d X
  · simpa only [hx, hp a ha, hp b hb, hp c hc, D.neg_1, D.neg_2, D.neg_5, negNeg] using hi a b X X c

abbrev dot (t : K) (u v : Vec3 K) : K :=
  letI := scalarRing R
  t * u.x * v.x + u.y * v.y + u.z * v.z

def model (c t : K) : AlgCurvature (vec3Space R) := by
  letI := scalarRing R
  let H := dot R t
  have rn (a : K) : R.neg a = -a := rfl
  have ra (a b : K) : R.add a b = a + b := rfl
  have rz : R.zero = (0 : K) := rfl
  refine ⟨fun u v w z => c * (H u z * H v w - H u w * H v z), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    dsimp [H, dot, vec3Space]
    try simp only [rn, ra, rz]
    ring

theorem flip (v : Vec3 K) :
    letI := scalarRing R
    reflect (vec3Space R) (vec3E0 R) v = ⟨v.x, -v.y, -v.z⟩ := by
  letI := scalarRing R
  change (⟨((1 + 1) * (v.x * 1 + v.y * 0 + v.z * 0)) * 1 + -v.x,
    ((1 + 1) * (v.x * 1 + v.y * 0 + v.z * 0)) * 0 + -v.y,
    ((1 + 1) * (v.x * 1 + v.y * 0 + v.z * 0)) * 0 + -v.z⟩ : Vec3 K) = _
  congr 1 <;> ring

theorem modelInv (c t : K) : CurvInv (reflect (vec3Space R) (vec3E0 R)) (model R c t) := by
  letI := scalarRing R
  intro u v w z
  simp only [flip R]
  dsimp [model, dot]
  ring

theorem model01 (c t : K) :
    letI := scalarRing R
    (model R c t).eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = c * t := by
  letI := scalarRing R
  change c * ((t * 1 * 1 + 0 * 0 + 0 * 0) * (t * 0 * 0 + 1 * 1 + 0 * 0) -
    (t * 1 * 0 + 0 * 1 + 0 * 0) * (t * 0 * 1 + 1 * 0 + 0 * 0)) = _
  ring

theorem model12 (c t : K) :
    (model R c t).eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = c := by
  letI := scalarRing R
  change c * ((t * 0 * 0 + 1 * 1 + 0 * 0) * (t * 0 * 0 + 0 * 0 + 1 * 1) -
    (t * 0 * 0 + 1 * 0 + 0 * 1) * (t * 0 * 0 + 0 * 1 + 1 * 0)) = _
  ring

end OMA.P_mo_264451

open OMA.P_mo_264451

theorem OMA.solution : type_of% @OMA.S_mo_264451.main := by
  refine ⟨fun _ _ => reflection, ?_, ?_, ?_⟩
  · intro K V R E X hX
    exact ⟨curvature R E X hX, derivative R E X hX⟩
  · intro K V R E X v hX hv hp
    letI := scalarRing R
    letI := vectorGroup R E
    letI := vectorModule R E
    have he := (reflection R E X hX).2.2.2.2.2.2.1 v |>.mp hv
    change E.g v X = (0 : K) at hp
    change v = E.g v X • X at he
    rw [hp, zero_smul] at he
    exact he
  · intro K R hn
    letI := scalarRing R
    have h01 (c t : K) := model01 R c t
    have h12 (c t : K) := model12 R c t
    refine ⟨model R 0 1, model R 1 1, model R 1 0, modelInv R 0 1, modelInv R 1 1,
      modelInv R 1 0, ?_, h12 0 1, ?_, h12 1 1, ?_, h12 1 0, ?_, ?_, ?_⟩
    · change _ = (0 : K)
      simpa only [zero_mul] using h01 0 1
    · change _ = (1 : K)
      simpa only [one_mul] using h01 1 1
    · change _ = (0 : K)
      simpa only [mul_zero] using h01 1 0
    · intro h
      apply hn
      change (1 : K) = 0
      simpa only [h, h12] using (h12 0 1)
    · intro h
      apply hn
      change (1 : K) = 0
      simpa only [h, h12] using (h12 0 1)
    · intro h
      apply hn
      change (1 : K) = 0
      have he := congrArg (fun m : AlgCurvature (vec3Space R) =>
        m.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R)) h
      simpa only [h01, one_mul] using he
