import OMAStatements.S_mo_447002

namespace OMA.P_mo_447002

open OMA.S_mo_447002

/-! ### Basic Group & Homomorphism Lemmas (zero `Classical.choice`) -/

private lemma grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.mul_one (G.inv G.one)
  rw [← h, G.inv_mul]

private lemma grp_inv_mul_rev (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]
  have h2 := congrArg (fun x => G.mul x (G.inv (G.mul a b))) h1
  rw [G.mul_assoc, G.mul_inv, G.mul_one, G.one_mul] at h2
  exact h2.symm

private lemma grp_inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a := by
  have h := congrArg (fun x => G.mul x a) (G.inv_mul (G.inv a))
  rw [G.mul_assoc, G.inv_mul, G.mul_one, G.one_mul] at h
  exact h

private lemma hom_map_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  have h := f.map_mul G.one G.one
  rw [G.one_mul] at h
  have h2 := congrArg (H.mul (H.inv (f.toFun G.one))) h
  rw [H.inv_mul, ← H.mul_assoc, H.inv_mul, H.one_mul] at h2
  exact h2.symm

private lemma hom_map_inv {G H : Grp} (f : GrpHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  have h1 : H.mul (f.toFun (G.inv a)) (f.toFun a) = H.one := by
    rw [← f.map_mul, G.inv_mul, hom_map_one]
  have h2 := congrArg (fun x => H.mul x (H.inv (f.toFun a))) h1
  rw [H.mul_assoc, H.mul_inv, H.mul_one, H.one_mul] at h2
  exact h2

private lemma evalWord_hom {G H : Grp} (f : GrpHom G H) (ρ : Nat → G.Carrier) :
    ∀ w : Word, f.toFun (evalWord G ρ w) = evalWord H (fun i => f.toFun (ρ i)) w
  | .one => hom_map_one f
  | .var _ => rfl
  | .inv w => by
    change f.toFun (G.inv (evalWord G ρ w)) = H.inv (evalWord H _ w)
    rw [hom_map_inv, evalWord_hom f ρ w]
  | .mul w₁ w₂ => by
    change f.toFun (G.mul (evalWord G ρ w₁) (evalWord G ρ w₂)) =
      H.mul (evalWord H _ w₁) (evalWord H _ w₂)
    rw [f.map_mul, evalWord_hom f ρ w₁, evalWord_hom f ρ w₂]

private lemma evalWord_prod (G H : Grp) (ρ : Nat → (prodGrp G H).Carrier) :
    ∀ w : Word,
      evalWord (prodGrp G H) ρ w =
        (evalWord G (fun i => (ρ i).1) w, evalWord H (fun i => (ρ i).2) w)
  | .one => rfl
  | .var _ => rfl
  | .inv w => by
    change ((prodGrp G H).inv (evalWord (prodGrp G H) ρ w)) = _
    rw [evalWord_prod G H ρ w]
    rfl
  | .mul w₁ w₂ => by
    change (prodGrp G H).mul (evalWord (prodGrp G H) ρ w₁) (evalWord (prodGrp G H) ρ w₂) = _
    rw [evalWord_prod G H ρ w₁, evalWord_prod G H ρ w₂]
    rfl

/-! ### Part 1(a) & 1(b): Direct Product Laws -/

private lemma part1a (G H : Grp) (w : Word) :
    HoldsIn (prodGrp G H) w ↔ HoldsIn G w ∧ HoldsIn H w := by
  constructor
  · intro h
    constructor
    · intro ρ
      have h1 := (evalWord_prod G H (fun i => (ρ i, H.one)) w).symm.trans (h (fun i => (ρ i, H.one)))
      exact congrArg Prod.fst h1
    · intro ρ
      have h1 := (evalWord_prod G H (fun i => (G.one, ρ i)) w).symm.trans (h (fun i => (G.one, ρ i)))
      exact congrArg Prod.snd h1
  · rintro ⟨hG, hH⟩ ρ
    rw [evalWord_prod, hG, hH]
    rfl

private lemma comm_one_left (G : Grp) (b : G.Carrier) :
    G.mul (G.mul (G.mul (G.inv G.one) (G.inv b)) G.one) b = G.one := by
  rw [grp_inv_one, G.one_mul, G.mul_one, G.inv_mul]

private lemma comm_one_right (G : Grp) (a : G.Carrier) :
    G.mul (G.mul (G.mul (G.inv a) (G.inv G.one)) a) G.one = G.one := by
  rw [grp_inv_one, G.mul_one, G.mul_one, G.inv_mul]

private lemma part1b (G H : Grp) (u v : Word) (hu : HoldsIn G u) (hv : HoldsIn H v) :
    HoldsIn (prodGrp G H) (commWord u v) := by
  rw [part1a]
  constructor
  · intro ρ
    change G.mul (G.mul (G.mul (G.inv (evalWord G ρ u)) (G.inv (evalWord G ρ v)))
      (evalWord G ρ u)) (evalWord G ρ v) = G.one
    rw [hu ρ]
    exact comm_one_left G (evalWord G ρ v)
  · intro ρ
    change H.mul (H.mul (H.mul (H.inv (evalWord H ρ u)) (H.inv (evalWord H ρ v)))
      (evalWord H ρ u)) (evalWord H ρ v) = H.one
    rw [hv ρ]
    exact comm_one_right H (evalWord H ρ u)

/-! ### Part 1(c): Complete Finite Equational Basis for `ℤ/mℤ × ℤ/nℤ` -/

private def grpPow (G : Grp) (x : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | n + 1 => G.mul (grpPow G x n) x

private def grpZPow (G : Grp) (x : G.Carrier) : Int → G.Carrier
  | Int.ofNat n => grpPow G x n
  | Int.negSucc n => G.inv (grpPow G x (n + 1))

private lemma grpPow_add (G : Grp) (x : G.Carrier) (a b : Nat) :
    grpPow G x (a + b) = G.mul (grpPow G x a) (grpPow G x b) := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (G.mul_one _).symm
  | succ b ih =>
    rw [Nat.add_succ]
    change G.mul (grpPow G x (a + b)) x = G.mul (grpPow G x a) (G.mul (grpPow G x b) x)
    rw [ih, G.mul_assoc]

private lemma grpPow_comm_one (G : Grp) (x : G.Carrier) (n : Nat) :
    G.mul x (grpPow G x n) = G.mul (grpPow G x n) x := by
  induction n with
  | zero => change G.mul x G.one = G.mul G.one x; rw [G.mul_one, G.one_mul]
  | succ n ih =>
    change G.mul x (G.mul (grpPow G x n) x) = G.mul (G.mul (grpPow G x n) x) x
    rw [← G.mul_assoc, ih]

private lemma grpPow_mul (G : Grp) (x : G.Carrier) (a b : Nat) :
    grpPow G x (a * b) = grpPow G (grpPow G x a) b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ b ih =>
    rw [Nat.mul_succ, grpPow_add, ih]
    rfl

private lemma grpPow_one (G : Grp) (n : Nat) : grpPow G G.one n = G.one := by
  induction n with
  | zero => rfl
  | succ n ih => change G.mul (grpPow G G.one n) G.one = G.one; rw [ih, G.one_mul]

private lemma grpZPow_neg (G : Grp) (x : G.Carrier) :
    ∀ a : Int, grpZPow G x (-a) = G.inv (grpZPow G x a)
  | Int.ofNat 0 => (grp_inv_one G).symm
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc n => (grp_inv_inv G (grpPow G x (n + 1))).symm

private lemma grpZPow_add_nat (G : Grp) (x : G.Carrier) (a : Int) (b : Nat) :
    grpZPow G x (a + (b : Int)) = G.mul (grpZPow G x a) (grpPow G x b) := by
  induction b generalizing a with
  | zero =>
    change grpZPow G x (a + 0) = G.mul (grpZPow G x a) G.one
    rw [Int.add_zero, G.mul_one]
  | succ b ih =>
    have h1 : a + ((b + 1 : Nat) : Int) = (a + 1) + (b : Int) := by
      have hnat : ((b + 1 : Nat) : Int) = 1 + (b : Int) := by
        change Int.ofNat (b + 1) = Int.ofNat 1 + Int.ofNat b
        rw [Nat.add_comm]
        rfl
      rw [hnat, ← Int.add_assoc]
    rw [h1, ih (a + 1)]
    have hstep : grpZPow G x (a + 1) = G.mul (grpZPow G x a) x := by
      cases a with
      | ofNat k => rfl
      | negSucc k =>
        cases k with
        | zero =>
          change G.one = G.mul (G.inv (G.mul G.one x)) x
          rw [G.one_mul, G.inv_mul]
        | succ k' =>
          change G.inv (grpPow G x (k' + 1)) = G.mul (G.inv (G.mul (grpPow G x (k' + 1)) x)) x
          rw [← grpPow_comm_one, grp_inv_mul_rev, G.mul_assoc, G.inv_mul, G.mul_one]
    rw [hstep, G.mul_assoc, grpPow_comm_one]
    rfl

private lemma grpZPow_add (G : Grp) (x : G.Carrier) (a b : Int) :
    grpZPow G x (a + b) = G.mul (grpZPow G x a) (grpZPow G x b) := by
  cases b with
  | ofNat n => exact grpZPow_add_nat G x a n
  | negSucc n =>
    have hcomm : G.mul (grpZPow G x (a + Int.negSucc n)) (grpPow G x (n + 1)) = grpZPow G x a := by
      rw [← grpZPow_add_nat]
      have h0 : a + Int.negSucc n + ((n + 1 : Nat) : Int) = a := by
        rw [Int.add_assoc]
        have h1 : Int.negSucc n + Int.ofNat (n + 1) = 0 := Int.add_left_neg (Int.ofNat (n + 1))
        change a + (Int.negSucc n + Int.ofNat (n + 1)) = a
        rw [h1, Int.add_zero]
      rw [h0]
    have h2 := congrArg (fun y => G.mul y (G.inv (grpPow G x (n + 1)))) hcomm
    rw [G.mul_assoc, G.mul_inv, G.mul_one] at h2
    exact h2

private lemma grpZPow_eq_one_of_dvd (G : Grp) (x : G.Carrier) (e : Nat)
    (he : grpPow G x e = G.one) (k : Int) (hdvd : (e : Int) ∣ k) :
    grpZPow G x k = G.one := by
  rcases hdvd with ⟨q, rfl⟩
  cases q with
  | ofNat m =>
    change grpPow G x (e * m) = G.one
    rw [grpPow_mul, he, grpPow_one]
  | negSucc m =>
    have hneg : (e : Int) * Int.negSucc m = -((e * (m + 1) : Nat) : Int) := by
      change Int.ofNat e * (-(Int.ofNat (m + 1))) = -(Int.ofNat (e * (m + 1)))
      rw [Int.mul_neg]
      rfl
    rw [hneg, grpZPow_neg]
    change G.inv (grpPow G x (e * (m + 1))) = G.one
    rw [grpPow_mul, he, grpPow_one, grp_inv_one]

private lemma comm_of_holds (K : Grp) (hcomm : HoldsIn K (commWord (.var 0) (.var 1))) :
    ∀ a b : K.Carrier, K.mul a b = K.mul b a := by
  intro a b
  have h := hcomm (fun i => match i with | 0 => a | _ => b)
  change K.mul (K.mul (K.mul (K.inv a) (K.inv b)) a) b = K.one at h
  have h1 := congrArg (K.mul a) h
  rw [K.mul_one, ← K.mul_assoc a, ← K.mul_assoc a, ← K.mul_assoc a, K.mul_inv, K.one_mul] at h1
  have h2 := congrArg (K.mul b) h1
  rw [← K.mul_assoc b, ← K.mul_assoc b, K.mul_inv, K.one_mul] at h2
  exact h2

private lemma evalWord_powWord (G : Grp) (ρ : Nat → G.Carrier) (w : Word) (n : Nat) :
    evalWord G ρ (powWord w n) = grpPow G (evalWord G ρ w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.mul (evalWord G ρ (powWord w n)) (evalWord G ρ w) =
      G.mul (grpPow G (evalWord G ρ w) n) (evalWord G ρ w)
    rw [ih]

private def varsOf : Word → List Nat
  | .one => []
  | .var i => [i]
  | .inv w => varsOf w
  | .mul w₁ w₂ => varsOf w₁ ++ varsOf w₂

private def insertDedup (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x = y then y :: ys else y :: insertDedup x ys

private def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => insertDedup x (dedup xs)

private lemma mem_insertDedup {x a : Nat} {l : List Nat} :
    a ∈ insertDedup x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil =>
    simp [insertDedup]
  | cons y ys ih =>
    unfold insertDedup
    match Nat.decEq x y with
    | isTrue hxy =>
      simp only [if_pos hxy, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h); exact Or.inl hxy; exact h
    | isFalse hxy =>
      simp only [if_neg hxy, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private lemma mem_dedup {a : Nat} {l : List Nat} : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    simp only [dedup, mem_insertDedup, ih, List.mem_cons]

private lemma nodup_insertDedup (x : Nat) (l : List Nat) (hl : l.Nodup) :
    (insertDedup x l).Nodup := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    unfold insertDedup
    match Nat.decEq x y with
    | isTrue hxy => simp only [if_pos hxy]; exact hl
    | isFalse hxy =>
      simp only [if_neg hxy]
      cases hl with
      | cons hy hys =>
        refine List.Pairwise.cons ?_ (ih hys)
        intro z hz
        rcases mem_insertDedup.mp hz with rfl | hmem
        · exact fun heq => hxy heq.symm
        · exact hy z hmem

private lemma nodup_dedup (l : List Nat) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact nodup_insertDedup x (dedup xs) ih

private def prodZPow (K : Grp) (ρ : Nat → K.Carrier) (e : Nat → Int) : List Nat → K.Carrier
  | [] => K.one
  | i :: is => K.mul (grpZPow K (ρ i) (e i)) (prodZPow K ρ e is)

private lemma prodZPow_mul (K : Grp) (hcomm : ∀ a b : K.Carrier, K.mul a b = K.mul b a)
    (ρ : Nat → K.Carrier) (e₁ e₂ : Nat → Int) (vs : List Nat) :
    K.mul (prodZPow K ρ e₁ vs) (prodZPow K ρ e₂ vs) =
      prodZPow K ρ (fun i => e₁ i + e₂ i) vs := by
  induction vs with
  | nil => exact K.one_mul K.one
  | cons i is ih =>
    change K.mul (K.mul (grpZPow K (ρ i) (e₁ i)) (prodZPow K ρ e₁ is))
                 (K.mul (grpZPow K (ρ i) (e₂ i)) (prodZPow K ρ e₂ is)) =
      K.mul (grpZPow K (ρ i) (e₁ i + e₂ i)) (prodZPow K ρ (fun j => e₁ j + e₂ j) is)
    rw [grpZPow_add, ← ih]
    rw [K.mul_assoc, ← K.mul_assoc (prodZPow K ρ e₁ is),
        hcomm (prodZPow K ρ e₁ is) (grpZPow K (ρ i) (e₂ i)),
        K.mul_assoc (grpZPow K (ρ i) (e₂ i)), ← K.mul_assoc]

private lemma prodZPow_inv (K : Grp) (hcomm : ∀ a b : K.Carrier, K.mul a b = K.mul b a)
    (ρ : Nat → K.Carrier) (e : Nat → Int) (vs : List Nat) :
    K.inv (prodZPow K ρ e vs) = prodZPow K ρ (fun i => -(e i)) vs := by
  induction vs with
  | nil => exact grp_inv_one K
  | cons i is ih =>
    change K.inv (K.mul (grpZPow K (ρ i) (e i)) (prodZPow K ρ e is)) =
      K.mul (grpZPow K (ρ i) (-(e i))) (prodZPow K ρ (fun j => -(e j)) is)
    rw [grp_inv_mul_rev, hcomm, ← grpZPow_neg, ih]

private lemma prodZPow_zero (K : Grp) (ρ : Nat → K.Carrier) (e : Nat → Int) (vs : List Nat)
    (hz : ∀ i ∈ vs, e i = 0) : prodZPow K ρ e vs = K.one := by
  induction vs with
  | nil => rfl
  | cons i is ih =>
    change K.mul (grpZPow K (ρ i) (e i)) (prodZPow K ρ e is) = K.one
    rw [hz i (List.mem_cons_self ..), ih (fun j hj => hz j (List.mem_cons_of_mem i hj))]
    exact K.one_mul K.one

private lemma prodZPow_var (K : Grp) (ρ : Nat → K.Carrier) (j : Nat) (vs : List Nat)
    (hnodup : vs.Nodup) (hmem : j ∈ vs) :
    prodZPow K ρ (fun i => if j = i then 1 else 0) vs = ρ j := by
  induction vs with
  | nil => nomatch hmem
  | cons i is ih =>
    cases hnodup with
    | cons hi his =>
      change K.mul (grpZPow K (ρ i) (if j = i then 1 else 0))
                   (prodZPow K ρ (fun k => if j = k then 1 else 0) is) = ρ j
      match Nat.decEq j i with
      | isTrue hji =>
        subst hji
        rw [if_pos rfl]
        have hz : prodZPow K ρ (fun k => if j = k then 1 else 0) is = K.one := by
          apply prodZPow_zero
          intro k hk
          have hne : j ≠ k := hi k hk
          simp only [if_neg hne]
        rw [hz, K.mul_one]
        exact K.one_mul (ρ j)
      | isFalse hji =>
        simp only [if_neg hji]
        have hmem_is : j ∈ is := by
          cases hmem with
          | head => exact absurd rfl hji
          | tail _ ht => exact ht
        change K.mul K.one _ = ρ j
        rw [K.one_mul]
        exact ih his hmem_is

private lemma evalWord_eq_prodZPow (K : Grp) (hcomm : ∀ a b : K.Carrier, K.mul a b = K.mul b a)
    (ρ : Nat → K.Carrier) (vs : List Nat) (hnodup : vs.Nodup) :
    ∀ w : Word, (∀ j ∈ varsOf w, j ∈ vs) →
      evalWord K ρ w = prodZPow K ρ (fun i => expSum i w) vs
  | .one, _ => (prodZPow_zero K ρ (fun _ => 0) vs (fun _ _ => rfl)).symm
  | .var j, hcov =>
    (prodZPow_var K ρ j vs hnodup (hcov j (List.mem_cons_self ..))).symm
  | .inv w, hcov => by
    change K.inv (evalWord K ρ w) = prodZPow K ρ (fun i => -(expSum i w)) vs
    rw [evalWord_eq_prodZPow K hcomm ρ vs hnodup w hcov, prodZPow_inv K hcomm]
  | .mul w₁ w₂, hcov => by
    change K.mul (evalWord K ρ w₁) (evalWord K ρ w₂) =
      prodZPow K ρ (fun i => expSum i w₁ + expSum i w₂) vs
    have h1 : ∀ j ∈ varsOf w₁, j ∈ vs :=
      fun j hj => hcov j (List.mem_append_left (varsOf w₂) hj)
    have h2 : ∀ j ∈ varsOf w₂, j ∈ vs :=
      fun j hj => hcov j (List.mem_append_right (varsOf w₁) hj)
    rw [evalWord_eq_prodZPow K hcomm ρ vs hnodup w₁ h1,
        evalWord_eq_prodZPow K hcomm ρ vs hnodup w₂ h2,
        prodZPow_mul K hcomm]

private lemma holdsIn_abelian_of_exp_dvd (K : Grp) (e : Nat)
    (hcomm : ∀ a b : K.Carrier, K.mul a b = K.mul b a)
    (hexp : ∀ x : K.Carrier, grpPow K x e = K.one)
    (w : Word) (hdvd : ∀ i : Nat, (e : Int) ∣ expSum i w) :
    HoldsIn K w := by
  intro ρ
  let vs := dedup (varsOf w)
  rw [evalWord_eq_prodZPow K hcomm ρ vs (nodup_dedup _) w (fun j hj => mem_dedup.mpr hj)]
  have hzero : ∀ l : List Nat, prodZPow K ρ (fun i => expSum i w) l = K.one := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      change K.mul (grpZPow K (ρ i) (expSum i w)) (prodZPow K ρ (fun j => expSum j w) is) = K.one
      rw [grpZPow_eq_one_of_dvd K (ρ i) e (hexp (ρ i)) (expSum i w) (hdvd i), ih, K.one_mul]
  exact hzero vs

private lemma zmodGrp_comm (m : Nat) (hm : 0 < m) (a b : (zmodGrp m hm).Carrier) :
    (zmodGrp m hm).mul a b = (zmodGrp m hm).mul b a := by
  apply Fin.ext
  change (a.val + b.val) % m = (b.val + a.val) % m
  rw [Nat.add_comm]

private lemma zmodGrp_pow_val (m : Nat) (hm : 0 < m) (x : (zmodGrp m hm).Carrier) (k : Nat) :
    (grpPow (zmodGrp m hm) x k).val = (k * x.val) % m := by
  induction k with
  | zero =>
    change 0 = (0 * x.val) % m
    rw [Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    change ((grpPow (zmodGrp m hm) x k).val + x.val) % m = ((k + 1) * x.val) % m
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]

private lemma zmodGrp_exp (m : Nat) (hm : 0 < m) (x : (zmodGrp m hm).Carrier) :
    grpPow (zmodGrp m hm) x m = (zmodGrp m hm).one := by
  apply Fin.ext
  rw [zmodGrp_pow_val, Nat.mul_mod_right]
  rfl

private lemma evalWord_zmod_basis (m : Nat) (hm : 0 < m) (i : Nat) :
    ∀ w : Word,
      ((evalWord (zmodGrp m hm)
        (fun j => if j = i then ⟨1 % m, Nat.mod_lt 1 hm⟩ else ⟨0, hm⟩) w).val : Int) % (m : Int) =
      (expSum i w) % (m : Int) := by
  intro w
  let ρ : Nat → (zmodGrp m hm).Carrier :=
    fun j => if j = i then ⟨1 % m, Nat.mod_lt 1 hm⟩ else ⟨0, hm⟩
  induction w with
  | one =>
    change (0 : Int) % (m : Int) = (0 : Int) % (m : Int)
    rfl
  | var j =>
    change ((ρ j).val : Int) % (m : Int) = (if j = i then (1 : Int) else 0) % (m : Int)
    match Nat.decEq j i with
    | isTrue hji =>
      subst hji
      simp only [ρ, ↓reduceIte]
      have h1 : ((1 % m : Nat) : Int) = (1 : Int) % (m : Int) := rfl
      change ((1 % m : Nat) : Int) % (m : Int) = (1 : Int) % (m : Int)
      rw [h1, Int.emod_emod]
    | isFalse hji =>
      simp only [ρ, hji, ↓reduceIte]
      rfl
  | inv w ih =>
    change ((((m - (evalWord (zmodGrp m hm) ρ w).val) % m : Nat) : Int)) % (m : Int) =
      (-(expSum i w)) % (m : Int)
    let a := (evalWord (zmodGrp m hm) ρ w).val
    have ha : a < m := (evalWord (zmodGrp m hm) ρ w).isLt
    have h1 : (((m - a) % m : Nat) : Int) % (m : Int) = ((m - a : Nat) : Int) % (m : Int) := by
      have hcast : (((m - a) % m : Nat) : Int) = ((m - a : Nat) : Int) % (m : Int) := rfl
      rw [hcast, Int.emod_emod]
    have h2 : ((m - a : Nat) : Int) = (m : Int) + -(a : Int) := by
      have hsub : (m - a) + a = m := Nat.sub_add_cancel (Nat.le_of_lt ha)
      have hcast : ((m - a : Nat) : Int) + (a : Int) = (m : Int) := by
        exact_mod_cast hsub
      have h3 := congrArg (· + -(a : Int)) hcast
      rw [Int.add_assoc, Int.add_right_neg, Int.add_zero] at h3
      exact h3
    rw [h1, h2, Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod]
    have hneg_mod : ∀ z : Int, (-z) % (m : Int) = (-(z % (m : Int))) % (m : Int) := by
      intro z
      have hneg1 : -z = (m : Int) * (-(z / (m : Int))) + -(z % (m : Int)) := by
        have hdm := congrArg Neg.neg (Int.mul_ediv_add_emod z (m : Int)).symm
        rw [Int.neg_add, ← Int.mul_neg] at hdm
        exact hdm
      rw [hneg1, Int.mul_add_emod_self_left]
    rw [hneg_mod (a : Int), hneg_mod (expSum i w), ih]
  | mul w₁ w₂ ih₁ ih₂ =>
    change (((((evalWord (zmodGrp m hm) ρ w₁).val + (evalWord (zmodGrp m hm) ρ w₂).val) % m : Nat) : Int)) % (m : Int) =
      (expSum i w₁ + expSum i w₂) % (m : Int)
    have hcast :
        ((((evalWord (zmodGrp m hm) ρ w₁).val + (evalWord (zmodGrp m hm) ρ w₂).val) % m : Nat) : Int) =
        (((evalWord (zmodGrp m hm) ρ w₁).val : Int) + ((evalWord (zmodGrp m hm) ρ w₂).val : Int)) % (m : Int) := rfl
    rw [hcast, Int.emod_emod, Int.add_emod, ih₁, ih₂, ← Int.add_emod]

private lemma holdsIn_zmod_iff (m : Nat) (hm : 0 < m) (w : Word) :
    HoldsIn (zmodGrp m hm) w ↔ ∀ i : Nat, (m : Int) ∣ expSum i w := by
  constructor
  · intro h i
    have hv := evalWord_zmod_basis m hm i w
    rw [h] at hv
    change (0 : Int) % (m : Int) = expSum i w % (m : Int) at hv
    rw [Int.zero_emod] at hv
    exact Int.dvd_of_emod_eq_zero hv.symm
  · intro hdvd
    exact holdsIn_abelian_of_exp_dvd (zmodGrp m hm) m (zmodGrp_comm m hm) (zmodGrp_exp m hm) w hdvd

private lemma int_lcm_dvd {m n : Nat} {k : Int} (hm : (m : Int) ∣ k) (hn : (n : Int) ∣ k) :
    ((Nat.lcm m n : Nat) : Int) ∣ k := by
  have hm' : m ∣ k.natAbs := Int.ofNat_dvd_left.mp hm
  have hn' : n ∣ k.natAbs := Int.ofNat_dvd_left.mp hn
  have hlcm : Nat.lcm m n ∣ k.natAbs := Nat.lcm_dvd hm' hn'
  exact Int.ofNat_dvd_left.mpr hlcm

private lemma part1c (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    (∀ w : Word,
      HoldsIn (prodGrp (zmodGrp m hm) (zmodGrp n hn)) w ↔
        ∀ i : Nat, (m : Int) ∣ expSum i w ∧ (n : Int) ∣ expSum i w) ∧
    (∀ K : Grp,
      HoldsIn K (commWord (.var 0) (.var 1)) →
      HoldsIn K (powWord (.var 0) (Nat.lcm m n)) →
      ∀ w : Word, HoldsIn (prodGrp (zmodGrp m hm) (zmodGrp n hn)) w → HoldsIn K w) := by
  have hiff : ∀ w : Word,
      HoldsIn (prodGrp (zmodGrp m hm) (zmodGrp n hn)) w ↔
        ∀ i : Nat, (m : Int) ∣ expSum i w ∧ (n : Int) ∣ expSum i w := by
    intro w
    rw [part1a, holdsIn_zmod_iff m hm w, holdsIn_zmod_iff n hn w]
    exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  refine ⟨hiff, ?_⟩
  intro K hcomm hexp w hw
  have hdvd : ∀ i : Nat, ((Nat.lcm m n : Nat) : Int) ∣ expSum i w := by
    intro i
    have hi := (hiff w).mp hw i
    exact int_lcm_dvd hi.1 hi.2
  have hexp' : ∀ x : K.Carrier, grpPow K x (Nat.lcm m n) = K.one := by
    intro x
    have h := hexp (fun _ => x)
    rw [evalWord_powWord] at h
    exact h
  exact holdsIn_abelian_of_exp_dvd K (Nat.lcm m n) (comm_of_holds K hcomm) hexp' w hdvd

/-! ### Part 1(d): Negative Witness for Direct Product -/

private lemma part1d :
    HoldsIn (zmodGrp 2 (by decide)) (powWord (.var 0) 2) ∧
    HoldsIn (zmodGrp 3 (by decide)) (powWord (.var 0) 3) ∧
    ¬ HoldsIn (prodGrp (zmodGrp 2 (by decide)) (zmodGrp 3 (by decide))) (powWord (.var 0) 2) ∧
    ¬ HoldsIn (prodGrp (zmodGrp 2 (by decide)) (zmodGrp 3 (by decide))) (powWord (.var 0) 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ
    rw [evalWord_powWord]
    exact zmodGrp_exp 2 (by decide) (ρ 0)
  · intro ρ
    rw [evalWord_powWord]
    exact zmodGrp_exp 3 (by decide) (ρ 0)
  · intro h
    have h1 := h (fun _ => (⟨0, by decide⟩, ⟨1, by decide⟩))
    have h2 : (⟨0, by decide⟩, ⟨2, by decide⟩) = ((⟨0, by decide⟩, ⟨0, by decide⟩) : Fin 2 × Fin 3) := h1
    have h3 : (2 : Nat) = 0 := congrArg (fun p => p.2.val) h2
    exact Nat.succ_ne_zero 1 h3
  · intro h
    have h1 := h (fun _ => (⟨1, by decide⟩, ⟨0, by decide⟩))
    have h2 : (⟨1, by decide⟩, ⟨0, by decide⟩) = ((⟨0, by decide⟩, ⟨0, by decide⟩) : Fin 2 × Fin 3) := h1
    have h3 : (1 : Nat) = 0 := congrArg (fun p => p.1.val) h2
    exact Nat.succ_ne_zero 0 h3

/-! ### Part 2: Semidirect Product Laws & Action Dependence -/

private lemma evalWord_subst (G : Grp) (ρ : Nat → G.Carrier) (σ : Nat → Word) :
    ∀ u : Word,
      evalWord G ρ (substWord u σ) = evalWord G (fun i => evalWord G ρ (σ i)) u
  | .one => rfl
  | .var _ => rfl
  | .inv u => by
    change G.inv (evalWord G ρ (substWord u σ)) = G.inv (evalWord G _ u)
    rw [evalWord_subst G ρ σ u]
  | .mul u₁ u₂ => by
    change G.mul (evalWord G ρ (substWord u₁ σ)) (evalWord G ρ (substWord u₂ σ)) =
      G.mul (evalWord G _ u₁) (evalWord G _ u₂)
    rw [evalWord_subst G ρ σ u₁, evalWord_subst G ρ σ u₂]

private def semidirectProj (N H : Grp) (φ : GrpAction H N) :
    GrpHom (semidirectGrp N H φ) H where
  toFun := Prod.snd
  map_mul := fun _ _ => rfl

private def semidirectIncl (N H : Grp) (φ : GrpAction H N) :
    GrpHom N (semidirectGrp N H φ) where
  toFun := fun n => (n, H.one)
  map_mul := fun a b => by
    apply Prod.ext
    · change N.mul a b = N.mul a (φ.act H.one b)
      rw [φ.act_one]
    · exact (H.one_mul H.one).symm

private lemma part2a (N H : Grp) (φ : GrpAction H N) (u : Word) (σ : Nat → Word)
    (hu : HoldsIn N u) (hσ : ∀ i : Nat, HoldsIn H (σ i)) :
    HoldsIn (semidirectGrp N H φ) (substWord u σ) := by
  intro ρ
  rw [evalWord_subst]
  let ρN : Nat → N.Carrier := fun i => (evalWord (semidirectGrp N H φ) ρ (σ i)).1
  have hlift : (fun i => evalWord (semidirectGrp N H φ) ρ (σ i)) =
      (fun i => (semidirectIncl N H φ).toFun (ρN i)) := by
    funext i
    apply Prod.ext
    · rfl
    · have hp := evalWord_hom (semidirectProj N H φ) ρ (σ i)
      exact hp.trans (hσ i (fun j => (ρ j).2))
  rw [hlift, ← evalWord_hom (semidirectIncl N H φ) ρN u, hu ρN]
  exact hom_map_one (semidirectIncl N H φ)

private lemma zmod_comm_law (m : Nat) (hm : 0 < m) :
    HoldsIn (zmodGrp m hm) (commWord (.var 0) (.var 1)) := by
  intro ρ
  change (zmodGrp m hm).mul
    ((zmodGrp m hm).mul ((zmodGrp m hm).mul ((zmodGrp m hm).inv (ρ 0)) ((zmodGrp m hm).inv (ρ 1)))
      (ρ 0)) (ρ 1) = (zmodGrp m hm).one
  rw [zmodGrp_comm m hm ((zmodGrp m hm).inv (ρ 0)) ((zmodGrp m hm).inv (ρ 1)),
      (zmodGrp m hm).mul_assoc ((zmodGrp m hm).inv (ρ 1)),
      (zmodGrp m hm).inv_mul, (zmodGrp m hm).mul_one, (zmodGrp m hm).inv_mul]

private lemma zmod_pow_law (m : Nat) (hm : 0 < m) (w : Word) :
    HoldsIn (zmodGrp m hm) (powWord w m) := by
  intro ρ
  rw [evalWord_powWord]
  exact zmodGrp_exp m hm (evalWord (zmodGrp m hm) ρ w)

private lemma zmod_comm_any (m : Nat) (hm : 0 < m) (w₁ w₂ : Word) :
    HoldsIn (zmodGrp m hm) (commWord w₁ w₂) := by
  intro ρ
  have h := zmod_comm_law m hm (fun i => match i with | 0 => evalWord (zmodGrp m hm) ρ w₁ | _ => evalWord (zmodGrp m hm) ρ w₂)
  exact h

private lemma part2b :
    HoldsIn s3Grp (commWord (commWord (.var 0) (.var 1)) (commWord (.var 2) (.var 3))) ∧
    HoldsIn s3Grp (powWord (.var 0) 6) ∧
    HoldsIn s3Grp (commWord (powWord (.var 0) 2) (powWord (.var 1) 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact part2a (zmodGrp 3 (by decide)) (zmodGrp 2 (by decide)) s3Action
      (commWord (.var 0) (.var 1))
      (fun i => match i with | 0 => commWord (.var 0) (.var 1) | _ => commWord (.var 2) (.var 3))
      (zmod_comm_law 3 (by decide))
      (fun i => by cases i <;> exact zmod_comm_any 2 (by decide) _ _)
  · have h6 : HoldsIn s3Grp (substWord (powWord (.var 0) 3) (fun _ => powWord (.var 0) 2)) :=
      part2a (zmodGrp 3 (by decide)) (zmodGrp 2 (by decide)) s3Action
        (powWord (.var 0) 3) (fun _ => powWord (.var 0) 2)
        (zmod_pow_law 3 (by decide) (.var 0))
        (fun _ => zmod_pow_law 2 (by decide) (.var 0))
    intro ρ
    have h := h6 ρ
    rw [evalWord_subst, evalWord_powWord, evalWord_powWord] at h
    rw [evalWord_powWord]
    have h23 : grpPow s3Grp (evalWord s3Grp ρ (.var 0)) 6 =
        grpPow s3Grp (grpPow s3Grp (evalWord s3Grp ρ (.var 0)) 2) 3 :=
      grpPow_mul s3Grp (evalWord s3Grp ρ (.var 0)) 2 3
    rw [h23]
    exact h
  · exact part2a (zmodGrp 3 (by decide)) (zmodGrp 2 (by decide)) s3Action
      (commWord (.var 0) (.var 1))
      (fun i => match i with | 0 => powWord (.var 0) 2 | _ => powWord (.var 1) 2)
      (zmod_comm_law 3 (by decide))
      (fun i => by cases i <;> exact zmod_pow_law 2 (by decide) _)

private lemma part2c :
    HoldsIn (semidirectGrp (zmodGrp 3 (by decide)) (zmodGrp 2 (by decide))
      (trivAction (zmodGrp 2 (by decide)) (zmodGrp 3 (by decide))))
      (commWord (.var 0) (.var 1)) ∧
    ¬ HoldsIn s3Grp (commWord (.var 0) (.var 1)) := by
  constructor
  · intro ρ
    have h := (part1a (zmodGrp 3 (by decide)) (zmodGrp 2 (by decide))
      (commWord (.var 0) (.var 1))).mpr
      ⟨zmod_comm_law 3 (by decide), zmod_comm_law 2 (by decide)⟩ ρ
    exact h
  · intro h
    have h1 := h (fun i => match i with
      | 0 => (⟨1, by decide⟩, ⟨0, by decide⟩)
      | _ => (⟨0, by decide⟩, ⟨1, by decide⟩))
    have h2 : (⟨1, by decide⟩, ⟨0, by decide⟩) = ((⟨0, by decide⟩, ⟨0, by decide⟩) : Fin 3 × Fin 2) := by
      have hv : (evalWord s3Grp (fun i => match i with
        | 0 => (⟨1, by decide⟩, ⟨0, by decide⟩)
        | _ => (⟨0, by decide⟩, ⟨1, by decide⟩)) (commWord (.var 0) (.var 1))).1.val = 1 := by
        decide
      have h0 : (evalWord s3Grp (fun i => match i with
        | 0 => (⟨1, by decide⟩, ⟨0, by decide⟩)
        | _ => (⟨0, by decide⟩, ⟨1, by decide⟩)) (commWord (.var 0) (.var 1))).1.val = 0 :=
        congrArg (fun p => p.1.val) h1
      exact absurd (hv.symm.trans h0) (Nat.succ_ne_zero 0)
    exact Nat.succ_ne_zero 0 (congrArg (fun p => p.1.val) h2)

/-! ### Part 3: Birkhoff H & S Preservation and Presentations vs. Laws -/

private lemma part3a :
    (∀ (G H : Grp) (f : GrpHom G H),
      (∀ y : H.Carrier, ∃ x : G.Carrier, f.toFun x = y) →
      ∀ w : Word, HoldsIn G w → HoldsIn H w) ∧
    (∀ (G H : Grp) (f : GrpHom G H),
      (∀ x₁ x₂ : G.Carrier, f.toFun x₁ = f.toFun x₂ → x₁ = x₂) →
      ∀ w : Word, HoldsIn H w → HoldsIn G w) := by
  constructor
  · intro G H f hsurj w hG ρ
    -- Constructively lift only the finitely many variables occurring in `w`!
    let vs := dedup (varsOf w)
    have hlift : ∀ (l : List Nat), ∃ ρG : Nat → G.Carrier, ∀ i ∈ l, f.toFun (ρG i) = ρ i := by
      intro l
      induction l with
      | nil => exact ⟨fun _ => G.one, fun _ h => nomatch h⟩
      | cons i is ih =>
        rcases ih with ⟨ρG, hρG⟩
        rcases hsurj (ρ i) with ⟨xi, hxi⟩
        refine ⟨fun j => if j = i then xi else ρG j, ?_⟩
        intro j hj
        match Nat.decEq j i with
        | isTrue hji => subst hji; simp only [↓reduceIte]; exact hxi
        | isFalse hji =>
          simp only [if_neg hji]
          cases hj with
          | head => exact absurd rfl hji
          | tail _ ht => exact hρG j ht
    rcases hlift vs with ⟨ρG, hρG⟩
    have heq : evalWord H (fun i => f.toFun (ρG i)) w = evalWord H ρ w := by
      have haux : ∀ u : Word, (∀ j ∈ varsOf u, j ∈ vs) →
          evalWord H (fun i => f.toFun (ρG i)) u = evalWord H ρ u := by
        intro u
        induction u with
        | one => intro _; rfl
        | var j => intro hc; exact hρG j (hc j (List.mem_cons_self ..))
        | inv u ih =>
          intro hc
          change H.inv (evalWord H _ u) = H.inv (evalWord H _ u)
          rw [ih hc]
        | mul u₁ u₂ ih₁ ih₂ =>
          intro hc
          change H.mul (evalWord H _ u₁) (evalWord H _ u₂) =
            H.mul (evalWord H _ u₁) (evalWord H _ u₂)
          rw [ih₁ (fun j hj => hc j (List.mem_append_left _ hj)),
              ih₂ (fun j hj => hc j (List.mem_append_right _ hj))]
      exact haux w (fun j hj => mem_dedup.mpr hj)
    rw [← heq, ← evalWord_hom f ρG w, hG ρG, hom_map_one f]
  · intro G H f hinj w hH ρ
    apply hinj
    rw [evalWord_hom f ρ w, hH (fun i => f.toFun (ρ i)), hom_map_one f]

private lemma part3b :
    s3Grp.mul (⟨0, by decide⟩, ⟨1, by decide⟩) (⟨0, by decide⟩, ⟨1, by decide⟩) = s3Grp.one ∧
    ¬ HoldsIn s3Grp (powWord (.var 0) 2) := by
  constructor
  · exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  · intro h
    have h1 := h (fun _ => (⟨1, by decide⟩, ⟨0, by decide⟩))
    have hval : (evalWord s3Grp (fun _ => (⟨1, by decide⟩, ⟨0, by decide⟩)) (powWord (.var 0) 2)).1.val = 2 := by
      decide
    have h0 : (evalWord s3Grp (fun _ => (⟨1, by decide⟩, ⟨0, by decide⟩)) (powWord (.var 0) 2)).1.val = 0 :=
      congrArg (fun p => p.1.val) h1
    exact Nat.succ_ne_zero 1 (hval.symm.trans h0)

end OMA.P_mo_447002

theorem OMA.solution : type_of% @OMA.S_mo_447002.main :=
  ⟨OMA.P_mo_447002.part1a, OMA.P_mo_447002.part1b, OMA.P_mo_447002.part1c,
   OMA.P_mo_447002.part1d, OMA.P_mo_447002.part2a, OMA.P_mo_447002.part2b,
   OMA.P_mo_447002.part2c, OMA.P_mo_447002.part3a, OMA.P_mo_447002.part3b⟩
