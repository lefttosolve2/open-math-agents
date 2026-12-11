import OMAStatements.S_mo_354755

/-!
# Proof of MathOverflow 354755: Algebraicity of Jordan Decomposition for Reductive Groups

Purely constructive proof (`[propext, Quot.sound]`, zero extra imports) establishing:
1. Uniqueness of multiplicative Jordan decomposition and functoriality for `JordanHom`.
2. Algebraicity of lattice-preserving `GL_n(ℤ)` automorphisms of `n`-tori `A^n` as explicit
   monomial group isomorphisms with inverse induced by `M⁻¹`.
3. Reductive decomposition `G = Z · S` reduces semisimple/unipotent/Jordan preservation for
   any group isomorphism `φ : G₁ → G₂` to the central torus `Z` and semisimple subgroup `S`.
4. Explicit Jordan parts `g_s = z · x_s`, `g_u = x_u ∈ S` in a connected reductive group,
   showing every unipotent element lies in `S = [G, G]`.
5. Non-reductive counterexample modeling `exp : ℂ → ℂ*` via the parity homomorphism
   `(ℤ, +) → (ℤ/2ℤ, +)` from a purely unipotent group to a purely semisimple group.
-/

namespace OMA.P_mo_354755

open OMA.S_mo_354755

/-! ### 1. Basic Explicit Group Lemmas -/

private theorem grp_mul_left_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_mul_right_cancel (G : Grp) {a b c : G.Carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  apply grp_mul_left_cancel G (a := G.one)
  rw [G.mul_inv, G.mul_one]

private theorem grp_inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a := by
  apply grp_mul_left_cancel G (a := G.inv a)
  rw [G.mul_inv, G.inv_mul]

private theorem grp_inv_mul_rev (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_left_cancel G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a),
      G.mul_inv, G.one_mul, G.mul_inv]

private theorem grp_comm_inv_left (G : Grp) {a b : G.Carrier}
    (h : G.mul a b = G.mul b a) : G.mul (G.inv a) b = G.mul b (G.inv a) := by
  apply grp_mul_left_cancel G (a := a)
  apply grp_mul_right_cancel G (c := a)
  calc G.mul (G.mul a (G.mul (G.inv a) b)) a
      = G.mul (G.mul (G.mul a (G.inv a)) b) a := by rw [← G.mul_assoc a (G.inv a) b]
    _ = G.mul b a := by rw [G.mul_inv, G.one_mul]
    _ = G.mul a b := h.symm
    _ = G.mul a (G.mul b (G.mul (G.inv a) a)) := by rw [G.inv_mul, G.mul_one]
    _ = G.mul a (G.mul (G.mul b (G.inv a)) a) := by rw [← G.mul_assoc b (G.inv a) a]
    _ = G.mul (G.mul a (G.mul b (G.inv a))) a := (G.mul_assoc a (G.mul b (G.inv a)) a).symm

private theorem grp_comm_inv_right (G : Grp) {a b : G.Carrier}
    (h : G.mul a b = G.mul b a) : G.mul a (G.inv b) = G.mul (G.inv b) a :=
  (grp_comm_inv_left G h.symm).symm

private theorem grp_eq_of_inv_mul_eq_one (G : Grp) {a b : G.Carrier}
    (h : G.mul (G.inv a) b = G.one) : b = a := by
  apply grp_mul_left_cancel G (a := G.inv a)
  rw [h, G.inv_mul]

private theorem grp_eq_of_mul_inv_eq_one (G : Grp) {a b : G.Carrier}
    (h : G.mul a (G.inv b) = G.one) : b = a := by
  apply grp_mul_right_cancel G (c := G.inv b)
  rw [G.mul_inv, h]

/-! ### 2. Part 1 & Part 2: Jordan Uniqueness and Functoriality -/

private theorem part1_jordan_unique (G : JordanGrp) (g s u : G.grp.Carrier)
    (h : IsJordanDecomp G g s u) : s = G.sPart g ∧ u = G.uPart g := by
  rcases h with ⟨hss, hunip, hmul, hcomm⟩
  have hgs : G.grp.mul g s = G.grp.mul s g := by
    calc G.grp.mul g s
        = G.grp.mul (G.grp.mul s u) s := by rw [hmul]
      _ = G.grp.mul s (G.grp.mul u s) := G.grp.mul_assoc s u s
      _ = G.grp.mul s (G.grp.mul s u) := by rw [← hcomm]
      _ = G.grp.mul s g := by rw [hmul]
  have hgu : G.grp.mul g u = G.grp.mul u g := by
    calc G.grp.mul g u
        = G.grp.mul (G.grp.mul s u) u := by rw [hmul]
      _ = G.grp.mul (G.grp.mul u s) u := by rw [hcomm]
      _ = G.grp.mul u (G.grp.mul s u) := G.grp.mul_assoc u s u
      _ = G.grp.mul u g := by rw [hmul]
  have hs_comm : G.grp.mul (G.sPart g) s = G.grp.mul s (G.sPart g) :=
    G.sPart_comm_centralizer g s hgs
  have hu_comm : G.grp.mul (G.uPart g) u = G.grp.mul u (G.uPart g) :=
    G.uPart_comm_centralizer g u hgu
  have heq : G.grp.mul (G.grp.inv (G.sPart g)) s = G.grp.mul (G.uPart g) (G.grp.inv u) := by
    have hsu : G.grp.mul (G.sPart g) (G.uPart g) = G.grp.mul s u := by
      rw [G.jordan_mul g, hmul]
    have h1 := congrArg (fun x => G.grp.mul (G.grp.inv (G.sPart g)) (G.grp.mul x (G.grp.inv u))) hsu
    rw [G.grp.mul_assoc (G.sPart g) (G.uPart g) (G.grp.inv u),
        ← G.grp.mul_assoc (G.grp.inv (G.sPart g)) (G.sPart g),
        G.grp.inv_mul, G.grp.one_mul] at h1
    rw [G.grp.mul_assoc s u (G.grp.inv u), G.grp.mul_inv, G.grp.mul_one] at h1
    exact h1.symm
  have h_is_ss : G.isSemisimple (G.grp.mul (G.grp.inv (G.sPart g)) s) :=
    G.ss_mul_comm _ _ (G.ss_inv _ (G.sPart_ss g)) hss (grp_comm_inv_left G.grp hs_comm)
  have h_is_unip : G.isUnipotent (G.grp.mul (G.uPart g) (G.grp.inv u)) :=
    G.unip_mul_comm _ _ (G.uPart_unip g) (G.unip_inv _ hunip) (grp_comm_inv_right G.grp hu_comm)
  have h_one_s : G.grp.mul (G.grp.inv (G.sPart g)) s = G.grp.one :=
    G.ss_and_unip_eq_one _ h_is_ss (heq ▸ h_is_unip)
  have h_one_u : G.grp.mul (G.uPart g) (G.grp.inv u) = G.grp.one :=
    heq.symm.trans h_one_s
  exact ⟨grp_eq_of_inv_mul_eq_one G.grp h_one_s, grp_eq_of_mul_inv_eq_one G.grp h_one_u⟩

private theorem part2_jordan_hom (G H : JordanGrp) (ψ : JordanHom G H) (g : G.grp.Carrier) :
    ψ.hom.toFun (G.sPart g) = H.sPart (ψ.hom.toFun g) ∧
    ψ.hom.toFun (G.uPart g) = H.uPart (ψ.hom.toFun g) := by
  apply part1_jordan_unique H (ψ.hom.toFun g)
  refine ⟨ψ.map_ss _ (G.sPart_ss g), ψ.map_unip _ (G.uPart_unip g), ?_, ?_⟩
  · rw [← ψ.hom.map_mul, G.jordan_mul]
  · rw [← ψ.hom.map_mul, ← ψ.hom.map_mul, G.jordan_comm]

/-! ### 3. Part 3: Algebraicity of `GL_n(ℤ)` Monomial Automorphisms of `A^n` -/

private theorem ab_inv_mul (A : AbGrp) (a b : A.grp.Carrier) :
    A.grp.inv (A.grp.mul a b) = A.grp.mul (A.grp.inv a) (A.grp.inv b) := by
  rw [grp_inv_mul_rev, A.mul_comm]

private theorem abPow_one (A : AbGrp) : ∀ k : Nat, abPow A A.grp.one k = A.grp.one
  | 0 => rfl
  | k + 1 => by simp only [abPow, abPow_one A k, A.grp.one_mul]

private theorem abPow_mul_distrib (A : AbGrp) (a b : A.grp.Carrier) :
    ∀ k : Nat, abPow A (A.grp.mul a b) k = A.grp.mul (abPow A a k) (abPow A b k)
  | 0 => (A.grp.one_mul A.grp.one).symm
  | k + 1 => by
      simp only [abPow, abPow_mul_distrib A a b k]
      rw [A.grp.mul_assoc, ← A.grp.mul_assoc (abPow A b k) a b,
          A.mul_comm (abPow A b k) a, A.grp.mul_assoc a (abPow A b k) b,
          ← A.grp.mul_assoc]

private theorem abPow_add (A : AbGrp) (a : A.grp.Carrier) (k : Nat) :
    ∀ l : Nat, abPow A a (k + l) = A.grp.mul (abPow A a k) (abPow A a l)
  | 0 => (A.grp.mul_one _).symm
  | l + 1 => by
      change abPow A a ((k + l) + 1) = A.grp.mul (abPow A a k) (abPow A a (l + 1))
      simp only [abPow, abPow_add A a k l, A.grp.mul_assoc]

private theorem abPow_inv (A : AbGrp) (a : A.grp.Carrier) :
    ∀ k : Nat, abPow A (A.grp.inv a) k = A.grp.inv (abPow A a k)
  | 0 => (grp_inv_one A.grp).symm
  | k + 1 => by
      simp only [abPow, abPow_inv A a k, ab_inv_mul]

private theorem abPow_mul (A : AbGrp) (a : A.grp.Carrier) (k : Nat) :
    ∀ l : Nat, abPow A (abPow A a k) l = abPow A a (k * l)
  | 0 => by simp only [Nat.mul_zero, abPow]
  | l + 1 => by
      simp only [Nat.mul_succ, abPow, abPow_mul A a k l, abPow_add]

private theorem abZPow_one (A : AbGrp) : ∀ z : Int, abZPow A A.grp.one z = A.grp.one
  | Int.ofNat k => abPow_one A k
  | Int.negSucc k => by simp only [abZPow, abPow_one A (k + 1), grp_inv_one]

private theorem abZPow_mul_distrib (A : AbGrp) (a b : A.grp.Carrier) :
    ∀ z : Int, abZPow A (A.grp.mul a b) z = A.grp.mul (abZPow A a z) (abZPow A b z)
  | Int.ofNat k => abPow_mul_distrib A a b k
  | Int.negSucc k => by
      simp only [abZPow, abPow_mul_distrib A a b (k + 1), ab_inv_mul]

private theorem abZPow_neg (A : AbGrp) (a : A.grp.Carrier) :
    ∀ z : Int, abZPow A a (-z) = A.grp.inv (abZPow A a z)
  | Int.ofNat 0 => by
      change abPow A a 0 = A.grp.inv (abPow A a 0)
      exact (grp_inv_one A.grp).symm
  | Int.ofNat (k + 1) => rfl
  | Int.negSucc k => by
      change abPow A a (k + 1) = A.grp.inv (A.grp.inv (abPow A a (k + 1)))
      exact (grp_inv_inv A.grp _).symm

private theorem abZPow_inv (A : AbGrp) (a : A.grp.Carrier) :
    ∀ z : Int, abZPow A (A.grp.inv a) z = A.grp.inv (abZPow A a z)
  | Int.ofNat k => abPow_inv A a k
  | Int.negSucc k => by
      simp only [abZPow, abPow_inv A a (k + 1)]

private theorem abZPow_sub_nat (A : AbGrp) (a : A.grp.Carrier) (m n : Nat) :
    A.grp.mul (abPow A a m) (A.grp.inv (abPow A a n)) =
    abZPow A a ((m : Int) - (n : Int)) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have hz : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
    rw [hz]
    change A.grp.mul (abPow A a m) (A.grp.inv (abPow A a n)) = abPow A a (m - n)
    have hpow : abPow A a m = A.grp.mul (abPow A a (m - n)) (abPow A a n) := by
      rw [← abPow_add, ← hm]
    rw [hpow, A.grp.mul_assoc, A.grp.mul_inv, A.grp.mul_one]
  · have hlt : m < n := Nat.lt_of_not_ge h
    have hn : n = m + ((n - m - 1) + 1) := by omega
    have hz : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
    rw [hz]
    change A.grp.mul (abPow A a m) (A.grp.inv (abPow A a n)) =
      A.grp.inv (abPow A a (n - m - 1 + 1))
    have hpow : abPow A a n = A.grp.mul (abPow A a m) (abPow A a (n - m - 1 + 1)) := by
      rw [← abPow_add, ← hn]
    rw [hpow, ab_inv_mul, ← A.grp.mul_assoc, A.grp.mul_inv, A.grp.one_mul]

private theorem abZPow_add (A : AbGrp) (a : A.grp.Carrier) (z₁ z₂ : Int) :
    abZPow A a (z₁ + z₂) = A.grp.mul (abZPow A a z₁) (abZPow A a z₂) := by
  cases z₁ with
  | ofNat m =>
    cases z₂ with
    | ofNat n =>
      exact abPow_add A a m n
    | negSucc n =>
      have h : (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by omega
      change abZPow A a ((m : Int) + Int.negSucc n) = _
      rw [h]
      exact (abZPow_sub_nat A a m (n + 1)).symm
  | negSucc m =>
    cases z₂ with
    | ofNat n =>
      have h : Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int) := by omega
      change abZPow A a (Int.negSucc m + (n : Int)) = _
      rw [h, A.mul_comm]
      exact (abZPow_sub_nat A a n (m + 1)).symm
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change A.grp.inv (abPow A a (m + n + 1 + 1)) =
        A.grp.mul (A.grp.inv (abPow A a (m + 1))) (A.grp.inv (abPow A a (n + 1)))
      have hk : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hk, abPow_add, ab_inv_mul]

private theorem abZPow_mul (A : AbGrp) (a : A.grp.Carrier) (z₁ z₂ : Int) :
    abZPow A (abZPow A a z₁) z₂ = abZPow A a (z₁ * z₂) := by
  cases z₁ with
  | ofNat m =>
    cases z₂ with
    | ofNat n =>
      exact abPow_mul A a m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change (m : Int) * (-(((n + 1 : Nat) : Int))) = -((m * (n + 1) : Nat) : Int)
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, abZPow_neg]
      change A.grp.inv (abPow A (abPow A a m) (n + 1)) = A.grp.inv (abPow A a (m * (n + 1)))
      rw [abPow_mul]
  | negSucc m =>
    cases z₂ with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change (-(((m + 1 : Nat) : Int))) * (n : Int) = -(((m + 1) * n : Nat) : Int)
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, abZPow_neg]
      change abPow A (A.grp.inv (abPow A a (m + 1))) n = A.grp.inv (abPow A a ((m + 1) * n))
      rw [abPow_inv, abPow_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-(((m + 1 : Nat) : Int))) * (-(((n + 1 : Nat) : Int))) =
          (((m + 1) * (n + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [h]
      change A.grp.inv (abPow A (A.grp.inv (abPow A a (m + 1))) (n + 1)) =
        abPow A a ((m + 1) * (n + 1))
      rw [abPow_inv, grp_inv_inv, abPow_mul]

private theorem finProd_one (A : AbGrp) :
    ∀ n : Nat, finProd A (fun _ : Fin n => A.grp.one) = A.grp.one
  | 0 => rfl
  | n + 1 => by simp only [finProd, finProd_one A n, A.grp.one_mul]

private theorem finProd_mul (A : AbGrp) :
    ∀ {n : Nat} (f g : Fin n → A.grp.Carrier),
      finProd A (fun i => A.grp.mul (f i) (g i)) = A.grp.mul (finProd A f) (finProd A g)
  | 0, _, _ => (A.grp.one_mul A.grp.one).symm
  | n + 1, f, g => by
      simp only [finProd, finProd_mul A (fun i => f i.castSucc) (fun i => g i.castSucc)]
      rw [A.grp.mul_assoc, ← A.grp.mul_assoc (finProd A (fun i => g i.castSucc)) (f (Fin.last n)),
          A.mul_comm (finProd A (fun i => g i.castSucc)) (f (Fin.last n)),
          A.grp.mul_assoc (f (Fin.last n)), ← A.grp.mul_assoc]

private theorem abZPow_finProd (A : AbGrp) (z : Int) :
    ∀ {n : Nat} (f : Fin n → A.grp.Carrier),
      abZPow A (finProd A f) z = finProd A (fun i => abZPow A (f i) z)
  | 0, _ => abZPow_one A z
  | n + 1, f => by
      simp only [finProd, abZPow_mul_distrib, abZPow_finProd A z (fun i => f i.castSucc)]

private theorem finProd_comm (A : AbGrp) :
    ∀ {m n : Nat} (h : Fin m → Fin n → A.grp.Carrier),
      finProd A (fun i => finProd A (fun j => h i j)) =
      finProd A (fun j => finProd A (fun i => h i j))
  | 0, n, _ => (finProd_one A n).symm
  | m + 1, n, h => by
      simp only [finProd]
      rw [finProd_comm A (fun i j => h i.castSucc j), ← finProd_mul]

private theorem finProd_abZPow_eq_intSum (A : AbGrp) (a : A.grp.Carrier) :
    ∀ {n : Nat} (f : Fin n → Int),
      finProd A (fun i => abZPow A a (f i)) = abZPow A a (intSum f)
  | 0, _ => rfl
  | n + 1, f => by
      simp only [finProd, intSum, finProd_abZPow_eq_intSum A a (fun i => f i.castSucc),
        abZPow_add]

private theorem finProd_single_one (A : AbGrp) :
    ∀ {n : Nat} (z : Fin n → A.grp.Carrier) (i : Fin n),
      finProd A (fun j => abZPow A (z j) (matId n i j)) = z i
  | 0, _, i => Fin.elim0 i
  | n + 1, z, i => by
      simp only [finProd]
      refine Fin.lastCases ?_ ?_ i
      · have hzero : (fun j : Fin n => abZPow A (z j.castSucc) (matId (n + 1) (Fin.last n) j.castSucc)) =
            (fun _ : Fin n => A.grp.one) := by
          funext j
          have hne : Fin.last n ≠ j.castSucc := fun h => by
            have := congrArg Fin.val h
            simp only [Fin.val_last, Fin.val_castSucc] at this
            omega
          simp only [matId, if_neg hne, abZPow, abPow]
        rw [hzero, finProd_one, A.grp.one_mul]
        simp only [matId, ↓reduceIte, abZPow, abPow, A.grp.one_mul]
      · intro i'
        have hlast : matId (n + 1) i'.castSucc (Fin.last n) = 0 := by
          have hne : i'.castSucc ≠ Fin.last n := fun h => by
            have := congrArg Fin.val h
            simp only [Fin.val_last, Fin.val_castSucc] at this
            omega
          simp only [matId, if_neg hne]
        rw [hlast]
        change A.grp.mul (finProd A (fun j : Fin n =>
          abZPow A (z j.castSucc) (matId (n + 1) i'.castSucc j.castSucc))) A.grp.one = z i'.castSucc
        rw [A.grp.mul_one]
        have heq : (fun j : Fin n => abZPow A (z j.castSucc) (matId (n + 1) i'.castSucc j.castSucc)) =
            (fun j : Fin n => abZPow A (z j.castSucc) (matId n i' j)) := by
          funext j
          have hiff : (i'.castSucc = j.castSucc) ↔ (i' = j) :=
            ⟨fun h => Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h),
             fun h => congrArg Fin.castSucc h⟩
          by_cases hij : i' = j
          · simp only [matId, hij, ↓reduceIte]
          · have hne : i'.castSucc ≠ j.castSucc := fun h => hij (hiff.mp h)
            simp only [matId, if_neg hij, if_neg hne]
        rw [heq, finProd_single_one A (fun j => z j.castSucc) i']

private theorem monomialMap_comp (A : AbGrp) {n : Nat} (M₁ M₂ : Fin n → Fin n → Int)
    (z : Fin n → A.grp.Carrier) :
    monomialMap A M₁ (monomialMap A M₂ z) = monomialMap A (matMul M₁ M₂) z := by
  funext i
  simp only [monomialMap, matMul]
  have h1 : (fun j => abZPow A (finProd A (fun k => abZPow A (z k) (M₂ j k))) (M₁ i j)) =
      (fun j => finProd A (fun k => abZPow A (z k) (M₁ i j * M₂ j k))) := by
    funext j
    rw [abZPow_finProd]
    congr 1
    funext k
    rw [abZPow_mul, Int.mul_comm]
  rw [h1, finProd_comm]
  congr 1
  funext k
  exact finProd_abZPow_eq_intSum A (z k) (fun j => M₁ i j * M₂ j k)

private theorem monomialMap_id (A : AbGrp) (n : Nat) (z : Fin n → A.grp.Carrier) :
    monomialMap A (matId n) z = z := by
  funext i
  exact finProd_single_one A z i

private def monomialHom (A : AbGrp) {n : Nat} (M : Fin n → Fin n → Int) :
    GrpHom (torusGrp A n) (torusGrp A n) where
  toFun := monomialMap A M
  map_one := by
    funext i
    simp only [monomialMap, torusGrp, abZPow_one, finProd_one]
  map_mul z w := by
    funext i
    simp only [monomialMap, torusGrp, abZPow_mul_distrib, finProd_mul]

private theorem part3_glz_torus_iso (A : AbGrp) (n : Nat) (M : GLZ n) :
    ∃ Φ : GrpIso (torusGrp A n) (torusGrp A n),
      (∀ z, Φ.toHom.toFun z = monomialMap A M.mat z) ∧
      (∀ z, Φ.invHom.toFun z = monomialMap A M.invMat z) := by
  refine ⟨{
    toHom := monomialHom A M.mat
    invHom := monomialHom A M.invMat
    left_inv := fun (z : Fin n → A.grp.Carrier) => by
      change monomialMap A M.invMat (monomialMap A M.mat z) = z
      rw [monomialMap_comp, M.inv_mul, monomialMap_id]
    right_inv := fun (z : Fin n → A.grp.Carrier) => by
      change monomialMap A M.mat (monomialMap A M.invMat z) = z
      rw [monomialMap_comp, M.mul_inv, monomialMap_id]
  }, fun _ => rfl, fun _ => rfl⟩

/-! ### 4. Part 5: Canonical Jordan Decomposition in a Connected Reductive Group `G = Z · S` -/

private theorem part5_reductive_jordan (G : ReductiveGrp) (g z x : G.base.grp.Carrier)
    (hz : G.inZ z) (hx : G.inS x) (hmul : G.base.grp.mul z x = g) :
    G.base.sPart g = G.base.grp.mul z (G.base.sPart x) ∧
    G.base.uPart g = G.base.uPart x ∧
    (G.base.isUnipotent g → G.inS g) := by
  have hdec : IsJordanDecomp G.base g (G.base.grp.mul z (G.base.sPart x)) (G.base.uPart x) := by
    refine ⟨?_, G.base.uPart_unip x, ?_, ?_⟩
    · exact G.base.ss_mul_comm z (G.base.sPart x) (G.Z_ss z hz) (G.base.sPart_ss x)
        (G.Z_central z (G.base.sPart x) hz)
    · rw [G.base.grp.mul_assoc, G.base.jordan_mul x, hmul]
    · calc G.base.grp.mul (G.base.grp.mul z (G.base.sPart x)) (G.base.uPart x)
          = G.base.grp.mul z (G.base.grp.mul (G.base.sPart x) (G.base.uPart x)) :=
            G.base.grp.mul_assoc _ _ _
        _ = G.base.grp.mul z (G.base.grp.mul (G.base.uPart x) (G.base.sPart x)) := by
            rw [G.base.jordan_comm x]
        _ = G.base.grp.mul (G.base.grp.mul z (G.base.uPart x)) (G.base.sPart x) :=
            (G.base.grp.mul_assoc _ _ _).symm
        _ = G.base.grp.mul (G.base.grp.mul (G.base.uPart x) z) (G.base.sPart x) := by
            rw [G.Z_central z (G.base.uPart x) hz]
        _ = G.base.grp.mul (G.base.uPart x) (G.base.grp.mul z (G.base.sPart x)) :=
            G.base.grp.mul_assoc _ _ _
  rcases part1_jordan_unique G.base g _ _ hdec with ⟨hs, hu⟩
  refine ⟨hs.symm, hu.symm, ?_⟩
  intro hunip
  have hdec_u : IsJordanDecomp G.base g G.base.grp.one g :=
    ⟨G.base.ss_one, hunip, G.base.grp.one_mul g,
      (G.base.grp.one_mul g).trans (G.base.grp.mul_one g).symm⟩
  have hg_eq : g = G.base.uPart g := (part1_jordan_unique G.base g _ _ hdec_u).2
  rw [hg_eq, ← hu]
  exact G.S_closed_uPart x hx

/-! ### 5. Part 4: Reductive Isomorphisms Preserve Jordan Decomposition -/

private theorem part4_reductive_iso_preserves_jordan
    (G₁ G₂ : ReductiveGrp) (φ : GrpIso G₁.base.grp G₂.base.grp)
    (hZ : ∀ z, G₁.inZ z → G₂.inZ (φ.toHom.toFun z))
    (hS_ss : ∀ x, G₁.inS x → G₁.base.isSemisimple x → G₂.base.isSemisimple (φ.toHom.toFun x))
    (hS_unip : ∀ x, G₁.inS x → G₁.base.isUnipotent x → G₂.base.isUnipotent (φ.toHom.toFun x)) :
    (∀ g, G₁.base.isSemisimple g ↔ G₂.base.isSemisimple (φ.toHom.toFun g)) ∧
    (∀ g, G₁.base.isUnipotent g ↔ G₂.base.isUnipotent (φ.toHom.toFun g)) ∧
    (∀ g s u, IsJordanDecomp G₁.base g s u →
      IsJordanDecomp G₂.base (φ.toHom.toFun g) (φ.toHom.toFun s) (φ.toHom.toFun u)) := by
  have hparts : ∀ g : G₁.base.grp.Carrier,
      IsJordanDecomp G₂.base (φ.toHom.toFun g)
        (φ.toHom.toFun (G₁.base.sPart g)) (φ.toHom.toFun (G₁.base.uPart g)) := by
    intro g
    rcases G₁.decomp g with ⟨z, x, hz, hx, hmul⟩
    rcases part5_reductive_jordan G₁ g z x hz hx hmul with ⟨hsg, hug, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsg, φ.toHom.map_mul]
      exact G₂.base.ss_mul_comm _ _ (G₂.Z_ss _ (hZ z hz))
        (hS_ss _ (G₁.S_closed_sPart x hx) (G₁.base.sPart_ss x))
        (G₂.Z_central _ _ (hZ z hz))
    · rw [hug]
      exact hS_unip _ (G₁.S_closed_uPart x hx) (G₁.base.uPart_unip x)
    · rw [← φ.toHom.map_mul, G₁.base.jordan_mul]
    · rw [← φ.toHom.map_mul, ← φ.toHom.map_mul, G₁.base.jordan_comm]
  have hss_iff : ∀ g, G₁.base.isSemisimple g ↔ G₂.base.isSemisimple (φ.toHom.toFun g) := by
    intro g
    constructor
    · intro hss
      have hdec : IsJordanDecomp G₁.base g g G₁.base.grp.one :=
        ⟨hss, G₁.base.unip_one, G₁.base.grp.mul_one g,
          (G₁.base.grp.mul_one g).trans (G₁.base.grp.one_mul g).symm⟩
      have hs : g = G₁.base.sPart g := (part1_jordan_unique G₁.base g _ _ hdec).1
      rw [hs]
      exact (hparts g).1
    · intro hss2
      have hdec2 : IsJordanDecomp G₂.base (φ.toHom.toFun g) (φ.toHom.toFun g) G₂.base.grp.one :=
        ⟨hss2, G₂.base.unip_one, G₂.base.grp.mul_one _,
          (G₂.base.grp.mul_one _).trans (G₂.base.grp.one_mul _).symm⟩
      have hu1 := (part1_jordan_unique G₂.base (φ.toHom.toFun g) _ _ (hparts g)).2
      have hu2 := (part1_jordan_unique G₂.base (φ.toHom.toFun g) _ _ hdec2).2
      have hfu : φ.toHom.toFun (G₁.base.uPart g) = φ.toHom.toFun G₁.base.grp.one := by
        rw [hu1, ← hu2, φ.toHom.map_one]
      have hu_one : G₁.base.uPart g = G₁.base.grp.one := by
        have h := congrArg φ.invHom.toFun hfu
        rw [φ.left_inv, φ.left_inv] at h
        exact h
      have hg_eq : g = G₁.base.sPart g := by
        calc g = G₁.base.grp.mul (G₁.base.sPart g) (G₁.base.uPart g) := (G₁.base.jordan_mul g).symm
          _ = G₁.base.grp.mul (G₁.base.sPart g) G₁.base.grp.one := by rw [hu_one]
          _ = G₁.base.sPart g := G₁.base.grp.mul_one _
      rw [hg_eq]
      exact G₁.base.sPart_ss g
  have hunip_iff : ∀ g, G₁.base.isUnipotent g ↔ G₂.base.isUnipotent (φ.toHom.toFun g) := by
    intro g
    constructor
    · intro hunip
      have hdec : IsJordanDecomp G₁.base g G₁.base.grp.one g :=
        ⟨G₁.base.ss_one, hunip, G₁.base.grp.one_mul g,
          (G₁.base.grp.one_mul g).trans (G₁.base.grp.mul_one g).symm⟩
      have hu : g = G₁.base.uPart g := (part1_jordan_unique G₁.base g _ _ hdec).2
      rw [hu]
      exact (hparts g).2.1
    · intro hunip2
      have hdec2 : IsJordanDecomp G₂.base (φ.toHom.toFun g) G₂.base.grp.one (φ.toHom.toFun g) :=
        ⟨G₂.base.ss_one, hunip2, G₂.base.grp.one_mul _,
          (G₂.base.grp.one_mul _).trans (G₂.base.grp.mul_one _).symm⟩
      have hs1 := (part1_jordan_unique G₂.base (φ.toHom.toFun g) _ _ (hparts g)).1
      have hs2 := (part1_jordan_unique G₂.base (φ.toHom.toFun g) _ _ hdec2).1
      have hfs : φ.toHom.toFun (G₁.base.sPart g) = φ.toHom.toFun G₁.base.grp.one := by
        rw [hs1, ← hs2, φ.toHom.map_one]
      have hs_one : G₁.base.sPart g = G₁.base.grp.one := by
        have h := congrArg φ.invHom.toFun hfs
        rw [φ.left_inv, φ.left_inv] at h
        exact h
      have hg_eq : g = G₁.base.uPart g := by
        calc g = G₁.base.grp.mul (G₁.base.sPart g) (G₁.base.uPart g) := (G₁.base.jordan_mul g).symm
          _ = G₁.base.grp.mul G₁.base.grp.one (G₁.base.uPart g) := by rw [hs_one]
          _ = G₁.base.uPart g := G₁.base.grp.one_mul _
      rw [hg_eq]
      exact G₁.base.uPart_unip g
  refine ⟨hss_iff, hunip_iff, ?_⟩
  intro g s u hdec
  rcases part1_jordan_unique G₁.base g s u hdec with ⟨hs, hu⟩
  rw [hs, hu]
  exact hparts g

/-! ### 6. Part 6: Non-Reductive Counterexample (`exp : ℂ → ℂ*` Phenomenon) -/

private def intAddGrp : Grp where
  Carrier := Int
  one := 0
  mul a b := a + b
  inv a := -a
  mul_assoc a b c := Int.add_assoc a b c
  one_mul a := Int.zero_add a
  mul_one a := Int.add_zero a
  inv_mul a := Int.add_left_neg a
  mul_inv a := Int.add_right_neg a

private def boolXorGrp : Grp where
  Carrier := Bool
  one := false
  mul := xor
  inv b := b
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

private def pureUnipIntGrp : JordanGrp where
  grp := intAddGrp
  isSemisimple x := x = intAddGrp.one
  isUnipotent _ := True
  ss_one := rfl
  unip_one := trivial
  ss_inv _ h := by rw [h]; rfl
  unip_inv _ _ := trivial
  ss_mul_comm _ _ h₁ h₂ _ := by rw [h₁, h₂]; rfl
  unip_mul_comm _ _ _ _ _ := trivial
  ss_and_unip_eq_one _ h _ := h
  sPart _ := intAddGrp.one
  uPart x := x
  sPart_ss _ := rfl
  uPart_unip _ := trivial
  jordan_mul (x : Int) := Int.zero_add x
  jordan_comm (x : Int) := (Int.zero_add x).trans (Int.add_zero x).symm
  sPart_comm_centralizer _ (h : Int) _ := (Int.zero_add h).trans (Int.add_zero h).symm
  uPart_comm_centralizer _ _ h := h

private def pureSSBoolGrp : JordanGrp where
  grp := boolXorGrp
  isSemisimple _ := True
  isUnipotent x := x = boolXorGrp.one
  ss_one := trivial
  unip_one := rfl
  ss_inv _ _ := trivial
  unip_inv _ h := h
  ss_mul_comm _ _ _ _ _ := trivial
  unip_mul_comm _ _ h₁ h₂ _ := by rw [h₁, h₂]; rfl
  ss_and_unip_eq_one _ _ h := h
  sPart x := x
  uPart _ := boolXorGrp.one
  sPart_ss _ := trivial
  uPart_unip _ := rfl
  jordan_mul (x : Bool) := by cases x <;> rfl
  jordan_comm (x : Bool) := by cases x <;> rfl
  sPart_comm_centralizer _ _ h := h
  uPart_comm_centralizer _ (h : Bool) _ := by cases h <;> rfl

private def parityFun (n : Int) : Bool := decide (n % 2 ≠ 0)

private def parityHom : GrpHom intAddGrp boolXorGrp where
  toFun (n : Int) := parityFun n
  map_one := rfl
  map_mul (a b : Int) := by
    change decide ((a + b) % 2 ≠ 0) = xor (decide (a % 2 ≠ 0)) (decide (b % 2 ≠ 0))
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha0, hb0, hab]
    · have hab : (a + b) % 2 = 1 := by omega
      simp [ha0, hb1, hab]
    · have hab : (a + b) % 2 = 1 := by omega
      simp [ha1, hb0, hab]
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha1, hb1, hab]

private theorem part6_non_reductive_counterexample :
    ∃ (G₁ G₂ : JordanGrp) (φ : GrpHom G₁.grp G₂.grp) (k u : G₁.grp.Carrier),
      (∀ y : G₂.grp.Carrier, ∃ x : G₁.grp.Carrier, φ.toFun x = y) ∧
      k ≠ G₁.grp.one ∧ φ.toFun k = G₂.grp.one ∧
      G₁.isUnipotent u ∧ u ≠ G₁.grp.one ∧
      G₂.isSemisimple (φ.toFun u) ∧ φ.toFun u ≠ G₂.grp.one ∧
      ¬ G₂.isUnipotent (φ.toFun u) := by
  refine ⟨pureUnipIntGrp, pureSSBoolGrp, parityHom, (2 : Int), (1 : Int),
    ?_, ?_, ?_, trivial, ?_, trivial, ?_, ?_⟩
  · intro (y : Bool)
    cases y with
    | false => exact ⟨(0 : Int), rfl⟩
    | true => exact ⟨(1 : Int), rfl⟩
  · change (2 : Int) ≠ 0; decide
  · change parityFun 2 = false; rfl
  · change (1 : Int) ≠ 0; decide
  · change parityFun 1 ≠ false; decide
  · change parityFun 1 ≠ false; decide

end OMA.P_mo_354755

/-- Verified constructive solution to MathOverflow 354755. -/
theorem OMA.solution : type_of% @OMA.S_mo_354755.main :=
  ⟨OMA.P_mo_354755.part1_jordan_unique,
   OMA.P_mo_354755.part2_jordan_hom,
   OMA.P_mo_354755.part3_glz_torus_iso,
   OMA.P_mo_354755.part4_reductive_iso_preserves_jordan,
   OMA.P_mo_354755.part5_reductive_jordan,
   OMA.P_mo_354755.part6_non_reductive_counterexample⟩
