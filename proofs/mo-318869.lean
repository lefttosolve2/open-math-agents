import OMAStatements.S_mo_318869
import Mathlib

-- Problem: mo-318869
-- Upstream: https://mathoverflow.net/questions/318869
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_318869
open OMA.S_mo_318869

lemma positive {n} (C : CurvatureSpace n) (u : Fin n → ℝ) (h : u ≠ 0) :
    0 < C.ip u u :=
  lt_of_le_of_ne (C.ip_nonneg u) fun e => h (C.ip_eq_zero u e.symm)

lemma both {n m} (C : CurvatureSpace n) (D : CurvatureSpace m)
    (u : Fin (n+m) → ℝ) (h : u ≠ 0) : 0 < prodIP C D u u := by
  unfold prodIP
  by_cases a : fstVec (n₁ := n) u = 0
  · have b : sndVec (n₁ := n) u ≠ 0 := by
      intro b
      apply h
      funext i
      by_cases hi : i.val < n
      · exact congrFun a ⟨i.val, hi⟩
      · have e := congrFun b ⟨i.val - n, by omega⟩
        simp only [sndVec, Pi.zero_apply, Nat.add_sub_of_le (le_of_not_gt hi)] at e
        exact e
    exact add_pos_of_nonneg_of_pos (C.ip_nonneg _) (positive D _ b)
  exact add_pos_of_pos_of_nonneg (positive C _ a) (D.ip_nonneg _)

lemma expandIP {n} (C : CurvatureSpace n) (u v : Fin n → ℝ) (c : ℝ) :
    C.ip (fun i => u i + c * v i) (fun i => u i + c * v i) =
    C.ip u u + 2*c*C.ip u v + c^2*C.ip v v := by
  rw [C.ip_add_left, C.ip_smul_left, C.ip_symm u, C.ip_symm v (fun i => _),
    C.ip_add_left, C.ip_add_left, C.ip_smul_left, C.ip_smul_left, C.ip_symm v u]
  ring

lemma geom {n m} (C : CurvatureSpace n) (D : CurvatureSpace m)
    (u v : Fin (n+m) → ℝ) (h : ∀ c : ℝ, u ≠ fun i => c * v i) (hv : v ≠ 0) :
    0 < prodIP C D u u * prodIP C D v v - prodIP C D u v ^ 2 := by
  have p := both C D v hv
  let c := -(prodIP C D u v / prodIP C D v v)
  have q := both C D (fun i => u i + c * v i) (by
    intro e
    apply h (-c)
    funext i
    have a := congrFun e i
    simp only [Pi.zero_apply] at a
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left a)
  change 0 < C.ip (fun i => fstVec u i + c * fstVec v i) (fun i => fstVec u i + c * fstVec v i) +
    D.ip (fun i => sndVec u i + c * sndVec v i) (fun i => sndVec u i + c * sndVec v i) at q
  rw [expandIP, expandIP] at q
  have r : 0 < prodIP C D u u + 2*c*prodIP C D u v + c^2*prodIP C D v v := by
    unfold prodIP
    linarith
  calc
    0 < _ := mul_pos r p
    _ = _ := by unfold c; field_simp; ring

lemma obstruction (G : Grp) (z : G.Carrier) (e : ℤ) (pairs : List (G.Carrier × G.Carrier))
    (hz : IsCentral G z) (he : e ≠ 0) (hp : commProd G pairs = zpow G z e) :
    ¬ HasVirtuallySplitCenter G z := by
  classical
  rintro ⟨d,H,⟨hd,t,ht⟩,k,f,_,hk,hf,hn⟩
  choose r hr hu using fun x => (show ∃ i, _ ∧ ∀ j, _ → j = i from ht x)
  let s := fun a i => r (G.mul (t i) a)
  let w := fun a i => G.mul (G.mul (t i) a) (G.inv (t (s a i)))
  have hw : ∀ a i, H.mem (w a i) := fun a i => hr _
  have law (a b) (i : Fin d) :
      s (G.mul a b) i = s b (s a i) ∧ w (G.mul a b) i = G.mul (w a i) (w b (s a i)) := by
    have eq : G.mul (w a i) (w b (s a i)) =
        G.mul (G.mul (t i) (G.mul a b)) (G.inv (t (s b (s a i)))) := by
      unfold w
      simp only [G.mul_assoc]
      rw [← G.mul_assoc (G.inv _), G.inv_mul_cancel, G.one_mul]
    have m := H.mul_mem (hw a i) (hw b (s a i))
    rw [eq] at m
    have u : s (G.mul a b) i = s b (s a i) := (hu _ _ m).symm
    exact ⟨u, by rw [eq, ← u]⟩
  have fixs (a) (ha : IsCentral G a) (hm : H.mem a) (i) :
      s a i = i ∧ w a i = a := by
    have eq : G.mul (G.mul (t i) a) (G.inv (t i)) = a := by
      rw [← ha, G.mul_assoc, G.mul_inv_cancel, G.mul_one]
    have u : s a i = i := (hu _ i (by rw [eq]; exact hm : H.mem (G.mul (G.mul (t i) a) (G.inv (t i))))).symm
    exact ⟨u, by unfold w; rw [u, eq]⟩
  have unit (i) := (fixs G.one (fun x => by rw [G.one_mul, G.mul_one]) H.one_mem i).1
  let perm (a) : Equiv.Perm (Fin d) :=
    ⟨s a, s (G.inv a), fun i => by rw [← (law _ _ _).1, G.mul_inv_cancel, unit],
      fun i => by rw [← (law _ _ _).1, G.inv_mul_cancel, unit]⟩
  let F := fun a => ∑ i, f (w a i)
  have add (a b) : F (G.mul a b) = F a + F b := by
    have re : (∑ i, f (w b (s a i))) = F b := Equiv.sum_comp (perm a) (fun i => f (w b i))
    rw [← re]
    unfold F
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(law _ _ _).2, hf _ _ (hw _ _) (hw _ _)]
  have zero : F G.one = 0 := by
    have h := add G.one G.one
    rw [G.one_mul] at h
    omega
  have neg (a) : F (G.inv a) = -F a := by
    have h := add a (G.inv a)
    rw [G.mul_inv_cancel, zero] at h
    omega
  have np (n) : F (powNat G z n) = n * F z := by
    induction n with
    | zero => simp [powNat, zero]
    | succ n ih => rw [powNat, add, ih]; push_cast; ring
  have zp : F (zpow G z e) = e * F z := by
    cases e with
    | ofNat n => exact np n
    | negSucc n => rw [zpow, neg, np, Int.negSucc_eq]; push_cast; ring
  have cp (l) : F (commProd G l) = 0 := by
    induction l with
    | nil => exact zero
    | cons x l ih =>
      obtain ⟨a,b⟩ := x
      simp only [commProd, OMA.S_mo_318869.comm, add, neg, ih]
      ring
  rw [← hp, cp] at zp
  have fz := (mul_eq_zero.mp zp.symm).resolve_left he
  have cen (n) : IsCentral G (powNat G z n) := by
    induction n with
    | zero => intro x; rw [powNat, G.one_mul, G.mul_one]
    | succ n ih => intro x; rw [powNat, G.mul_assoc, hz, ← G.mul_assoc, ih, G.mul_assoc]
  have eq : F (powNat G z k) = (d : ℤ) * f (powNat G z k) := by
    unfold F
    simp [(fun i => (fixs _ (cen k) hk i).2)]
  rw [np, fz, mul_zero] at eq
  exact mul_ne_zero (by positivity : (d : ℤ) ≠ 0) hn eq.symm

lemma fiberPow (g) (hg : 0 < g) (e : ℤ) (k : ℤ) :
    zpow (surfaceCircleGrp g hg e) (fiberGen g) k = (fun _ => (0,0), k) := by
  have aux (n : ℕ) : powNat (surfaceCircleGrp g hg e) (fiberGen g) n =
      (fun _ => (0,0), (n : ℤ)) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [powNat]; rw [ih]; simp [surfaceCircleGrp, fiberGen]
  cases k with
  | ofNat n => exact aux n
  | negSucc n => simp only [zpow]; rw [aux, Int.negSucc_eq]; simp [surfaceCircleGrp]

lemma trivialIndex (G : Grp) :
    HasFiniteIndex G ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩ 1 := by
  exact ⟨by decide, fun _ => G.one, fun _ => ⟨0,trivial,fun i _ => Subsingleton.elim i _⟩⟩

lemma pad (G : Grp) (n) :
    commProd G (List.replicate n (G.one,G.one)) = G.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, commProd, ih, OMA.S_mo_318869.comm, G.one_mul,
      G.one_mul, G.mul_one, show G.inv G.one = G.one by
        simpa only [G.mul_one] using G.inv_mul_cancel G.one, G.one_mul]

lemma actionMul (A B : SL2Z) (v) : (A.mul B).act v = A.act (B.act v) := by
  apply Prod.ext <;> simp only [SL2Z.mul, SL2Z.act] <;> ring

lemma undo (A : SL2Z) (v) : A.inv.act (A.act v) = v := by
  apply Prod.ext
  · simp only [SL2Z.inv, SL2Z.act]
    linear_combination v.1 * A.det_eq
  · simp only [SL2Z.inv, SL2Z.act]
    linear_combination v.2 * A.det_eq

def P (A : SL2Z) : Equiv.Perm (ℤ × ℤ) :=
  ⟨A.act,A.inv.act,undo A,fun v => by
    have h := undo A.inv v
    simpa [SL2Z.inv, SL2Z.act] using h⟩

lemma pn (A : SL2Z) (n : ℕ) (v) : (A.powNat n).act v = (P A ^ n) v := by
  induction n generalizing v with
  | zero => simp [SL2Z.powNat, SL2Z.one, SL2Z.act]
  | succ n ih => rw [SL2Z.powNat, actionMul, ih, pow_succ]; rfl

lemma pz (A : SL2Z) (n : ℤ) (v) : (A.zpow n).act v = (P A ^ n) v := by
  cases n with
  | ofNat n => rw [SL2Z.zpow, pn, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc n =>
    rw [SL2Z.zpow, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    apply (P A ^ (n+1)).injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, ← pn]
    exact (P (A.powNat (n+1))).apply_symm_apply v

lemma az (A : SL2Z) (v) : (A.zpow 0).act v = v := by rw [pz, zpow_zero]; rfl

lemma aa (A : SL2Z) (n m : ℤ) (v) :
    (A.zpow (n+m)).act v = (A.zpow n).act ((A.zpow m).act v) := by
  rw [pz, pz, pz, zpow_add]; rfl

lemma plus (A : SL2Z) (v w : ℤ × ℤ) : A.act (v+w) = A.act v + A.act w := by
  apply Prod.ext <;> simp [SL2Z.act] <;> ring

lemma act0 (A : SL2Z) : A.act 0 = 0 := by ext <;> simp [SL2Z.act]

def T (A : SL2Z) : Grp where
  Carrier := (ℤ × ℤ) × ℤ
  mul x y := (x.1 + (A.zpow x.2).act y.1, x.2 + y.2)
  inv x := ((A.zpow (-x.2)).act (-x.1), -x.2)
  one := (0,0)
  mul_assoc := by intros; simp only [aa, plus, add_assoc]
  one_mul := by intros; simp [az]
  mul_one := by intros; simp [act0]
  inv_mul_cancel := by intros; simp [← plus, act0]
  mul_inv_cancel := by intros; simp [← aa, az]

def evenH (A : SL2Z) : Subgrp (T A) where
  mem x := 2 ∣ x.2
  one_mem := dvd_zero _
  mul_mem := dvd_add
  inv_mem := fun h => dvd_neg.mpr h

lemma periodic (A : SL2Z) (ha : A = SL2Z.one ∨ A = SL2Z.negOne) :
    ∃ n H, HasFiniteIndex (T A) H n ∧ IsAbelianSubgrp (T A) H := by
  refine ⟨2, evenH A, ⟨by decide, fun i => (0, i.val), ?_⟩, ?_⟩
  · intro x
    change ∃! i : Fin 2, (2 : ℤ) ∣ x.2 + -(i.val : ℤ)
    by_cases h : 2 ∣ x.2
    · refine ⟨0, by simp [h], ?_⟩
      intro i hi
      apply Fin.ext
      change i.val = 0
      omega
    · refine ⟨1, ?_, ?_⟩
      · change (2 : ℤ) ∣ x.2 + -1
        omega
      intro i hi
      apply Fin.ext
      change i.val = 1
      omega
  · have sq : P A ^ 2 = 1 := by
      ext v <;> rcases ha with rfl|rfl <;>
        simp [pow_two, Equiv.Perm.mul_apply, P, SL2Z.act, SL2Z.one, SL2Z.negOne]
    have fixv (n : ℤ) (h : 2 ∣ n) (v) : (A.zpow n).act v = v := by
      obtain ⟨m,rfl⟩ := h
      rw [pz, zpow_mul, show P A ^ (2 : ℤ) = 1 by simpa using sq, one_zpow]
      rfl
    intro x y hx hy
    change (x.1 + (A.zpow x.2).act y.1, x.2+y.2) = (y.1 + (A.zpow y.2).act x.1, y.2+x.2)
    rw [fixv _ hx, fixv _ hy, add_comm, add_comm x.2]

lemma hit {G : Grp} {H : Subgrp G} {n} (hi : HasFiniteIndex G H n)
    (f : ℕ → G.Carrier) (add : ∀ i j, f (i+j) = G.mul (f i) (f j)) :
    ∃ k : ℕ, 0 < k ∧ H.mem (f k) := by
  obtain ⟨_,t,h⟩ := hi
  choose r hr using fun i => (h (f i)).exists
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite r
  have step (a b) (lt : a < b) (eq : r a = r b) :
      ∃ k : ℕ, 0 < k ∧ H.mem (f k) := by
    refine ⟨b-a, by omega, ?_⟩
    have hb := hr b
    rw [← eq, show f b = G.mul (f (b-a)) (f a) by rw [← add, Nat.sub_add_cancel lt.le],
      G.mul_assoc] at hb
    have m := H.mul_mem hb (H.inv_mem (hr a))
    rwa [G.mul_assoc, G.mul_inv_cancel, G.mul_one] at m
  rcases ne.lt_or_gt with l|l
  · exact step i j l e
  exact step j i l e.symm

lemma catNo (n) (H : Subgrp (T catMap)) (hi : HasFiniteIndex (T catMap) H n) :
    ¬ IsAbelianSubgrp (T catMap) H := by
  obtain ⟨k,hk,hx⟩ := hit hi (fun i => ((i,0),0)) (by
    intros; simp [T, az, Prod.mk_add_mk])
  obtain ⟨m,hm,hy⟩ := hit hi (fun i => (0,i)) (by intros; simp [T, act0])
  intro ab
  have eq := congrArg (fun x : (ℤ × ℤ) × ℤ => x.1.2) (ab _ _ hx hy)
  change (((k,0) : ℤ × ℤ) + (catMap.zpow 0).act 0).2 =
    ((0 : ℤ × ℤ) + (catMap.zpow (m : ℤ)).act (k,0)).2 at eq
  rw [act0, add_zero, zero_add, pz, zpow_natCast, ← pn] at eq
  have grow (i : ℕ) : 0 < (catMap.powNat i).c + (catMap.powNat i).d ∧
      0 ≤ (catMap.powNat i).c := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [SL2Z.powNat]
      simp only [SL2Z.mul, show catMap.a = 2 from rfl, show catMap.b = 1 from rfl,
        show catMap.c = 1 from rfl, show catMap.d = 1 from rfl]
      constructor <;> linarith
  have pos : 0 < (catMap.powNat m).c := by
    cases m with
    | zero => omega
    | succ i =>
      rw [SL2Z.powNat]
      simp only [SL2Z.mul, show catMap.a = 2 from rfl, show catMap.c = 1 from rfl]
      linarith [grow i]
  simp only [SL2Z.act, mul_zero, add_zero] at eq
  exact (ne_of_gt (mul_pos pos (by exact_mod_cast hk : (0 : ℤ) < k))) eq.symm

lemma solv (A) (a b c d : (T A).Carrier) :
    OMA.S_mo_318869.comm (T A) (OMA.S_mo_318869.comm (T A) a b)
      (OMA.S_mo_318869.comm (T A) c d) = (T A).one := by
  have h (x y : (T A).Carrier) : (OMA.S_mo_318869.comm (T A) x y).2 = 0 := by
    simp only [OMA.S_mo_318869.comm,T]
    abel
  generalize hx : OMA.S_mo_318869.comm (T A) a b = x
  generalize hy : OMA.S_mo_318869.comm (T A) c d = y
  have u : x.2 = 0 := hx ▸ h a b
  have v : y.2 = 0 := hy ▸ h c d
  simp only [OMA.S_mo_318869.comm, T, u, v, neg_zero, add_zero, az]
  exact Prod.ext (by dsimp; abel) rfl

end OMA.Aux_mo_318869

open OMA.S_mo_318869 OMA.Aux_mo_318869

theorem OMA.solution : type_of% @OMA.S_mo_318869.main := by
  refine ⟨?_, obstruction, ?_, ?_⟩
  · intro n m C D u v h hv
    have p := geom C D u v h hv
    exact ⟨p, div_nonpos_of_nonpos_of_nonneg
      (add_nonpos (C.R_nonpos _ _) (D.R_nonpos _ _)) p.le⟩
  · intro g hg e
    let G := surfaceCircleGrp g hg e
    have cen : IsCentral G (fiberGen g) := by
      intro x
      simp [G, surfaceCircleGrp, fiberGen, add_comm]
    let a : G.Carrier := (fun _ => (1,0),0)
    let b : G.Carrier := (fun _ => (0,1),0)
    let l := (a,b) :: List.replicate (g-1) (G.one,G.one)
    have rel : commProd G l = zpow G (fiberGen g) e := by
      unfold l
      rw [commProd, pad, G.mul_one]
      unfold G
      rw [fiberPow]
      simp [OMA.S_mo_318869.comm, a, b, surfaceCircleGrp]
    refine ⟨cen, ?_, ⟨l, by simp [l]; omega, rel⟩, ?_⟩
    · intro k hk
      rw [fiberPow]
      exact fun eq => hk (congrArg Prod.snd eq)
    · constructor
      · intro hs
        by_contra he
        exact obstruction G _ e l cen he rel hs
      · rintro rfl
        refine ⟨1, _, trivialIndex _, 1, fun x => x.2, by decide, trivial, ?_, ?_⟩
        · intros; simp [surfaceCircleGrp]
        · simp [powNat, surfaceCircleGrp, fiberGen]
  · intro A
    refine ⟨T A, fun x => x, fun x => x, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ => rfl, ?_, periodic A⟩
    rintro rfl
    exact ⟨solv catMap, catNo⟩
