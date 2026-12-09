import OMAStatements.S_mo_21875

namespace OMA.S_mo_21875

section Helpers

private theorem kf_add_right_neg (k : KField) (a : k.Carrier) :
    k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

private theorem kf_add_left_cancel (k : KField) {a b c : k.Carrier}
    (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
  exact h1

private theorem kf_eq_neg_of_add_eq_zero (k : KField) {a b : k.Carrier}
    (h : k.add a b = k.zero) : a = k.neg b := by
  apply kf_add_left_cancel k (a := b)
  rw [k.add_comm b a, h, kf_add_right_neg]

private theorem kf_neg_neg (k : KField) (a : k.Carrier) : k.neg (k.neg a) = a :=
  (kf_eq_neg_of_add_eq_zero k (kf_add_right_neg k a)).symm

private theorem kf_mul_zero (k : KField) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.add (k.mul a k.zero) k.zero := by
    rw [← k.left_distrib, k.zero_add, k.add_zero]
  exact kf_add_left_cancel k h

private theorem kf_inv_mul_cancel (k : KField) (a : k.Carrier) (ha : a ≠ k.zero) :
    k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv_cancel a ha]

private theorem kf_sub_eq_zero_iff (k : KField) (a b : k.Carrier) :
    k.add a (k.neg b) = k.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := kf_eq_neg_of_add_eq_zero k h
    rw [kf_neg_neg] at h1
    exact h1
  · intro h
    rw [h, kf_add_right_neg]

private theorem kv_add_right_neg {k : KField} (V : KVec k) (a : V.Carrier) :
    V.add a (V.neg a) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem kv_add_left_cancel {k : KField} (V : KVec k) {a b c : V.Carrier}
    (h : V.add a b = V.add a c) : b = c := by
  have h1 := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private theorem kv_eq_neg_of_add_eq_zero {k : KField} (V : KVec k) {a b : V.Carrier}
    (h : V.add a b = V.zero) : a = V.neg b := by
  apply kv_add_left_cancel V (a := b)
  rw [V.add_comm b a, h, kv_add_right_neg]

private theorem kv_zero_smul {k : KField} (V : KVec k) (a : V.Carrier) :
    V.smul k.zero a = V.zero := by
  have h : V.add (V.smul k.zero a) (V.smul k.zero a) = V.add (V.smul k.zero a) V.zero := by
    rw [← V.add_smul, k.zero_add, V.add_zero]
  exact kv_add_left_cancel V h

private theorem kv_neg_smul {k : KField} (V : KVec k) (r : k.Carrier) (a : V.Carrier) :
    V.smul (k.neg r) a = V.neg (V.smul r a) := by
  apply kv_eq_neg_of_add_eq_zero V
  rw [← V.add_smul, k.add_left_neg, kv_zero_smul]

private theorem wl_add_right_neg (L : WeightLatticeData) (a : L.P) :
    L.add a (L.neg a) = L.zero := by
  rw [L.add_comm, L.add_left_neg]

private theorem wl_add_left_cancel (L : WeightLatticeData) {a b c : L.P}
    (h : L.add a b = L.add a c) : b = c := by
  have h1 := congrArg (L.add (L.neg a)) h
  rw [← L.add_assoc, ← L.add_assoc, L.add_left_neg, L.zero_add, L.zero_add] at h1
  exact h1

private theorem wl_eq_neg_of_add_eq_zero (L : WeightLatticeData) {a b : L.P}
    (h : L.add a b = L.zero) : a = L.neg b := by
  apply wl_add_left_cancel L (a := b)
  rw [L.add_comm b a, h, wl_add_right_neg]

private theorem wl_neg_neg (L : WeightLatticeData) (a : L.P) : L.neg (L.neg a) = a :=
  (wl_eq_neg_of_add_eq_zero L (wl_add_right_neg L a)).symm

private theorem wl_neg_add (L : WeightLatticeData) (a b : L.P) :
    L.neg (L.add a b) = L.add (L.neg a) (L.neg b) := by
  symm
  apply wl_eq_neg_of_add_eq_zero L
  rw [L.add_assoc, ← L.add_assoc (L.neg b) a b, L.add_comm (L.neg b) a,
    L.add_assoc a (L.neg b) b, L.add_left_neg, L.add_zero, L.add_left_neg]

private theorem wl_eq_of_sub_eq_zero (L : WeightLatticeData) {a b : L.P}
    (h : L.add a (L.neg b) = L.zero) : b = a := by
  have h1 := wl_eq_neg_of_add_eq_zero L h
  rw [wl_neg_neg] at h1
  exact h1.symm

end Helpers

section Part1_Claim1

private theorem claim1_tensor_extreme
    (k : KField) (L : WeightLatticeData) (HIdx NIdx : Type)
    (M1 M2 : LieWeightRep k L HIdx NIdx) (TP : LieTensorProduct M1 M2)
    (w : L.W) (lam nu : L.P) (e1 : M1.V.Carrier) (e2 : M2.V.Carrier)
    (h1 : IsExtremeVec M1 w (L.wAct w lam) e1)
    (h2 : IsExtremeVec M2 w (L.wAct w nu) e2) :
    IsExtremeVec TP.T w (L.wAct w (L.add lam nu)) (TP.tens e1 e2) := by
  rcases h1 with ⟨h1_ne, h1_wt, h1_n⟩
  rcases h2 with ⟨h2_ne, h2_wt, h2_n⟩
  refine ⟨TP.tens_ne_zero e1 e2 h1_ne h2_ne, ?_, ?_⟩
  · intro h
    rw [TP.hAct_tens, h1_wt h, h2_wt h, TP.tens_smul_left, TP.tens_smul_right,
      ← TP.T.V.add_smul, ← TP.evalWt_eq1, ← TP.evalWt_eq2, ← TP.T.evalWt_add, ← L.wAct_add]
  · intro x
    rw [TP.nAct_tens, h1_n x, h2_n x, TP.tens_zero_left, TP.tens_zero_right, TP.T.V.zero_add]

end Part1_Claim1

section Part2_DominanceAndCharacters

private theorem dominance_extreme_unique
    (L : WeightLatticeData) (w : L.W) (lam nu mu eta : L.P)
    (hmu : LeW L w mu (L.wAct w lam))
    (heta : LeW L w eta (L.wAct w nu))
    (hsum : L.add mu eta = L.wAct w (L.add lam nu)) :
    mu = L.wAct w lam ∧ eta = L.wAct w nu := by
  let a := L.wAct (L.wInv w) (L.add (L.wAct w lam) (L.neg mu))
  let b := L.wAct (L.wInv w) (L.add (L.wAct w nu) (L.neg eta))
  have hab : L.add a b = L.zero := by
    dsimp only [a, b]
    rw [← L.wAct_add]
    have hinner : L.add (L.add (L.wAct w lam) (L.neg mu)) (L.add (L.wAct w nu) (L.neg eta)) =
        L.zero := by
      rw [L.add_assoc (L.wAct w lam) (L.neg mu), ← L.add_assoc (L.neg mu) (L.wAct w nu),
        L.add_comm (L.neg mu) (L.wAct w nu), L.add_assoc (L.wAct w nu) (L.neg mu),
        ← L.add_assoc (L.wAct w lam) (L.wAct w nu), ← L.wAct_add, ← wl_neg_add, hsum,
        wl_add_right_neg]
    rw [hinner, L.wAct_zero]
  have ⟨ha0, hb0⟩ := L.pos_pointed a b hmu heta hab
  have h1 : L.add (L.wAct w lam) (L.neg mu) = L.zero := by
    have h := congrArg (L.wAct w) ha0
    dsimp only [a] at h
    rw [L.wAct_inv_right, L.wAct_zero] at h
    exact h
  have h2 : L.add (L.wAct w nu) (L.neg eta) = L.zero := by
    have h := congrArg (L.wAct w) hb0
    dsimp only [b] at h
    rw [L.wAct_inv_right, L.wAct_zero] at h
    exact h
  exact ⟨wl_eq_of_sub_eq_zero L h1, wl_eq_of_sub_eq_zero L h2⟩

private theorem charConv_term_zero_of_ne
    (L : WeightLatticeData) (w : L.W) (lam nu : L.P)
    (chi1 : ExtremeCharacter L w (L.wAct w lam))
    (chi2 : ExtremeCharacter L w (L.wAct w nu))
    (p : L.P × L.P) (hsum : L.add p.1 p.2 = L.wAct w (L.add lam nu))
    (hne : p ≠ (L.wAct w lam, L.wAct w nu)) :
    chi1.mult p.1 * chi2.mult p.2 = 0 := by
  cases hm1 : chi1.mult p.1 with
  | zero => exact Nat.zero_mul _
  | succ k1 =>
    cases hm2 : chi2.mult p.2 with
    | zero => exact Nat.mul_zero _
    | succ k2 =>
      have h1 : LeW L w p.1 (L.wAct w lam) := chi1.supp_le p.1 (by rw [hm1]; exact Nat.succ_ne_zero k1)
      have h2 : LeW L w p.2 (L.wAct w nu) := chi2.supp_le p.2 (by rw [hm2]; exact Nat.succ_ne_zero k2)
      have ⟨hp1, hp2⟩ := dominance_extreme_unique L w lam nu p.1 p.2 h1 h2 hsum
      exact False.elim (hne (Prod.ext hp1 hp2))

private theorem charConvSum_zero_of_not_mem
    (L : WeightLatticeData) (w : L.W) (lam nu : L.P)
    (chi1 : ExtremeCharacter L w (L.wAct w lam))
    (chi2 : ExtremeCharacter L w (L.wAct w nu))
    (pairs : List (L.P × L.P))
    (hsums : ∀ p ∈ pairs, L.add p.1 p.2 = L.wAct w (L.add lam nu))
    (hnot : (L.wAct w lam, L.wAct w nu) ∉ pairs) :
    charConvSum chi1.mult chi2.mult pairs = 0 := by
  induction pairs with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [charConvSum]
    have hhd_ne : hd ≠ (L.wAct w lam, L.wAct w nu) := fun heq =>
      hnot (by rw [← heq]; exact List.mem_cons_self)
    have hhd_zero : chi1.mult hd.1 * chi2.mult hd.2 = 0 :=
      charConv_term_zero_of_ne L w lam nu chi1 chi2 hd (hsums hd List.mem_cons_self) hhd_ne
    have htl_zero : charConvSum chi1.mult chi2.mult tl = 0 :=
      ih (fun p hp => hsums p (List.mem_cons_of_mem hd hp))
        (fun hmem => hnot (List.mem_cons_of_mem hd hmem))
    rw [hhd_zero, htl_zero]

private theorem charConvSum_eq_one
    (L : WeightLatticeData) (w : L.W) (lam nu : L.P)
    (chi1 : ExtremeCharacter L w (L.wAct w lam))
    (chi2 : ExtremeCharacter L w (L.wAct w nu))
    (pairs : List (L.P × L.P))
    (hsums : ∀ p ∈ pairs, L.add p.1 p.2 = L.wAct w (L.add lam nu))
    (hnodup : pairs.Nodup)
    (hmem : (L.wAct w lam, L.wAct w nu) ∈ pairs) :
    charConvSum chi1.mult chi2.mult pairs = 1 := by
  induction pairs with
  | nil => cases hmem
  | cons hd tl ih =>
    have ⟨hhd_not_tl, htl_nodup⟩ := List.nodup_cons.mp hnodup
    rcases List.mem_cons.mp hmem with htop | hin_tl
    · dsimp only [charConvSum]
      have htl_not : (L.wAct w lam, L.wAct w nu) ∉ tl := by
        rw [htop]
        exact hhd_not_tl
      have htl_zero := charConvSum_zero_of_not_mem L w lam nu chi1 chi2 tl
        (fun p hp => hsums p (List.mem_cons_of_mem hd hp)) htl_not
      rw [← htop, chi1.top_mult, chi2.top_mult, htl_zero]
    · dsimp only [charConvSum]
      have hhd_ne : hd ≠ (L.wAct w lam, L.wAct w nu) := fun heq =>
        hhd_not_tl (heq ▸ hin_tl)
      have hhd_zero := charConv_term_zero_of_ne L w lam nu chi1 chi2 hd
        (hsums hd List.mem_cons_self) hhd_ne
      have htl_one := ih (fun p hp => hsums p (List.mem_cons_of_mem hd hp)) htl_nodup hin_tl
      rw [hhd_zero, htl_one, Nat.zero_add]

end Part2_DominanceAndCharacters

section Part3_Claim2

private theorem claim2_unique_invertible_scalar
    (k : KField) (V : KVec k) (InSpace : V.Carrier → Prop) (gen img : V.Carrier)
    (hspan : IsOneDimSpanned V InSpace gen)
    (himg : InSpace img) (himg_ne : img ≠ V.zero) :
    ∃ c : k.Carrier, c ≠ k.zero ∧ gen = V.smul c img ∧
      ∀ c' : k.Carrier, gen = V.smul c' img → c' = c := by
  rcases hspan with ⟨_, _, hgen_span⟩
  rcases hgen_span img himg with ⟨d, hd⟩
  have hd_ne : d ≠ k.zero := by
    intro hd0
    rw [hd0, kv_zero_smul] at hd
    exact himg_ne hd
  refine ⟨k.inv d, ?_, ?_, ?_⟩
  · intro hinv0
    have h1 := k.mul_inv_cancel d hd_ne
    rw [hinv0, kf_mul_zero] at h1
    exact k.zero_ne_one h1
  · rw [hd, ← V.mul_smul, kf_inv_mul_cancel k d hd_ne, V.one_smul]
  · intro c' hc'
    apply Classical.byContradiction
    intro hne
    let diff := k.add c' (k.neg (k.inv d))
    have hdiff_ne : diff ≠ k.zero := fun h0 =>
      hne ((kf_sub_eq_zero_iff k c' (k.inv d)).mp h0)
    have hsmul0 : V.smul diff img = V.zero := by
      dsimp only [diff]
      rw [V.add_smul, kv_neg_smul, ← hc', hd, ← V.mul_smul, kf_inv_mul_cancel k d hd_ne,
        V.one_smul, kv_add_right_neg]
    have himg0 : img = V.zero := by
      calc img = V.smul k.one img := (V.one_smul img).symm
        _ = V.smul (k.mul (k.inv diff) diff) img := by rw [kf_inv_mul_cancel k diff hdiff_ne]
        _ = V.smul (k.inv diff) (V.smul diff img) := V.mul_smul _ _ _
        _ = V.smul (k.inv diff) V.zero := by rw [hsmul0]
        _ = V.zero := by
              have h2 : V.add (V.smul (k.inv diff) V.zero) (V.smul (k.inv diff) V.zero) =
                  V.add (V.smul (k.inv diff) V.zero) V.zero := by
                rw [← V.smul_add, V.zero_add, V.add_zero]
              exact kv_add_left_cancel V h2
    exact himg_ne himg0

end Part3_Claim2

section Part4_Sl2F5Witness

private abbrev f5Inv (a : Fin 5) : Fin 5 :=
  match a with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4

private abbrev f5Field : KField where
  Carrier := Fin 5
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := f5Inv
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

private theorem f5_right_distrib (r s x : Fin 5) :
    (f5Field.add r s) * x = r * x + s * x := by
  revert r s x; decide

private abbrev f5Vec2 : KVec f5Field where
  Carrier := Fin 5 × Fin 5
  zero := (0, 0)
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  neg := fun a => (-a.1, -a.2)
  smul := fun r a => (r * a.1, r * a.2)
  add_assoc := fun _ _ _ => Prod.ext (f5Field.add_assoc _ _ _) (f5Field.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (f5Field.add_comm _ _) (f5Field.add_comm _ _)
  zero_add := fun _ => Prod.ext (f5Field.zero_add _) (f5Field.zero_add _)
  add_zero := fun _ => Prod.ext (f5Field.add_zero _) (f5Field.add_zero _)
  add_left_neg := fun _ => Prod.ext (f5Field.add_left_neg _) (f5Field.add_left_neg _)
  one_smul := fun _ => Prod.ext (f5Field.one_mul _) (f5Field.one_mul _)
  mul_smul := fun r s _ => Prod.ext (f5Field.mul_assoc r s _) (f5Field.mul_assoc r s _)
  smul_add := fun r _ _ => Prod.ext (f5Field.left_distrib r _ _) (f5Field.left_distrib r _ _)
  add_smul := fun r s _ => Prod.ext (f5_right_distrib r s _) (f5_right_distrib r s _)

private abbrev f5Vec3 : KVec f5Field where
  Carrier := Fin 5 × Fin 5 × Fin 5
  zero := (0, 0, 0)
  add := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  neg := fun a => (-a.1, -a.2.1, -a.2.2)
  smul := fun r a => (r * a.1, r * a.2.1, r * a.2.2)
  add_assoc := fun _ _ _ => Prod.ext (f5Field.add_assoc _ _ _)
    (Prod.ext (f5Field.add_assoc _ _ _) (f5Field.add_assoc _ _ _))
  add_comm := fun _ _ => Prod.ext (f5Field.add_comm _ _)
    (Prod.ext (f5Field.add_comm _ _) (f5Field.add_comm _ _))
  zero_add := fun _ => Prod.ext (f5Field.zero_add _)
    (Prod.ext (f5Field.zero_add _) (f5Field.zero_add _))
  add_zero := fun _ => Prod.ext (f5Field.add_zero _)
    (Prod.ext (f5Field.add_zero _) (f5Field.add_zero _))
  add_left_neg := fun _ => Prod.ext (f5Field.add_left_neg _)
    (Prod.ext (f5Field.add_left_neg _) (f5Field.add_left_neg _))
  one_smul := fun _ => Prod.ext (f5Field.one_mul _)
    (Prod.ext (f5Field.one_mul _) (f5Field.one_mul _))
  mul_smul := fun r s _ => Prod.ext (f5Field.mul_assoc r s _)
    (Prod.ext (f5Field.mul_assoc r s _) (f5Field.mul_assoc r s _))
  smul_add := fun r _ _ => Prod.ext (f5Field.left_distrib r _ _)
    (Prod.ext (f5Field.left_distrib r _ _) (f5Field.left_distrib r _ _))
  add_smul := fun r s _ => Prod.ext (f5_right_distrib r s _)
    (Prod.ext (f5_right_distrib r s _) (f5_right_distrib r s _))

private abbrev f5Vec4 : KVec f5Field where
  Carrier := (Fin 5 × Fin 5) × (Fin 5 × Fin 5)
  zero := ((0, 0), (0, 0))
  add := fun a b => ((a.1.1 + b.1.1, a.1.2 + b.1.2), (a.2.1 + b.2.1, a.2.2 + b.2.2))
  neg := fun a => ((-a.1.1, -a.1.2), (-a.2.1, -a.2.2))
  smul := fun r a => ((r * a.1.1, r * a.1.2), (r * a.2.1, r * a.2.2))
  add_assoc := fun _ _ _ => Prod.ext
    (Prod.ext (f5Field.add_assoc _ _ _) (f5Field.add_assoc _ _ _))
    (Prod.ext (f5Field.add_assoc _ _ _) (f5Field.add_assoc _ _ _))
  add_comm := fun _ _ => Prod.ext
    (Prod.ext (f5Field.add_comm _ _) (f5Field.add_comm _ _))
    (Prod.ext (f5Field.add_comm _ _) (f5Field.add_comm _ _))
  zero_add := fun _ => Prod.ext
    (Prod.ext (f5Field.zero_add _) (f5Field.zero_add _))
    (Prod.ext (f5Field.zero_add _) (f5Field.zero_add _))
  add_zero := fun _ => Prod.ext
    (Prod.ext (f5Field.add_zero _) (f5Field.add_zero _))
    (Prod.ext (f5Field.add_zero _) (f5Field.add_zero _))
  add_left_neg := fun _ => Prod.ext
    (Prod.ext (f5Field.add_left_neg _) (f5Field.add_left_neg _))
    (Prod.ext (f5Field.add_left_neg _) (f5Field.add_left_neg _))
  one_smul := fun _ => Prod.ext
    (Prod.ext (f5Field.one_mul _) (f5Field.one_mul _))
    (Prod.ext (f5Field.one_mul _) (f5Field.one_mul _))
  mul_smul := fun r s _ => Prod.ext
    (Prod.ext (f5Field.mul_assoc r s _) (f5Field.mul_assoc r s _))
    (Prod.ext (f5Field.mul_assoc r s _) (f5Field.mul_assoc r s _))
  smul_add := fun r _ _ => Prod.ext
    (Prod.ext (f5Field.left_distrib r _ _) (f5Field.left_distrib r _ _))
    (Prod.ext (f5Field.left_distrib r _ _) (f5Field.left_distrib r _ _))
  add_smul := fun r s _ => Prod.ext
    (Prod.ext (f5_right_distrib r s _) (f5_right_distrib r s _))
    (Prod.ext (f5_right_distrib r s _) (f5_right_distrib r s _))

private theorem f5_neg_add (a b : Fin 5) : -(a + b) = -a + -b := by revert a b; decide
private theorem f5_mul_neg (r a : Fin 5) : -(r * a) = r * -a := by revert r a; decide
private theorem f5_mul_zero (r : Fin 5) : (0 : Fin 5) = r * 0 := by revert r; decide
private theorem f5_zero_add_zero : (0 : Fin 5) = 0 + 0 := by decide
private theorem f5_two_mul_add (a b : Fin 5) : 2 * (a + b) = 2 * a + 2 * b := by revert a b; decide
private theorem f5_neg_two_mul_add (a b : Fin 5) : -2 * (a + b) = -2 * a + -2 * b := by revert a b; decide
private theorem f5_two_mul_smul (r a : Fin 5) : 2 * (r * a) = r * (2 * a) := by revert r a; decide
private theorem f5_neg_two_mul_smul (r a : Fin 5) : -2 * (r * a) = r * (-2 * a) := by revert r a; decide
private theorem f5_add_swap (a b c d : Fin 5) : (a + b) + (c + d) = (a + c) + (b + d) := by revert a b c d; decide

private abbrev sl2V1 : Sl2Rep f5Field where
  V := f5Vec2
  H := fun p => (p.1, -p.2)
  E := fun p => (p.2, 0)
  F := fun p => (0, p.1)
  H_add := fun u v => Prod.ext rfl (f5_neg_add u.2 v.2)
  H_smul := fun r v => Prod.ext rfl (f5_mul_neg r v.2)
  E_add := fun _ _ => Prod.ext rfl f5_zero_add_zero
  E_smul := fun r _ => Prod.ext rfl (f5_mul_zero r)
  F_add := fun _ _ => Prod.ext f5_zero_add_zero rfl
  F_smul := fun r _ => Prod.ext (f5_mul_zero r) rfl
  comm_HE := fun v => Prod.ext
    ((by decide : ∀ x : Fin 5, x + -(-x) = (1 + 1) * x) v.2)
    (by decide : -(0 : Fin 5) + -0 = (1 + 1) * 0)
  comm_HF := fun v => Prod.ext
    (by decide : (0 : Fin 5) + -0 = -(1 + 1) * 0)
    ((by decide : ∀ x : Fin 5, -x + -x = -(1 + 1) * x) v.1)
  comm_EF := fun v => Prod.ext
    ((by decide : ∀ x : Fin 5, x + -0 = x) v.1)
    ((by decide : ∀ x : Fin 5, 0 + -x = -x) v.2)

private abbrev sl2V2 : Sl2Rep f5Field where
  V := f5Vec3
  H := fun p => (2 * p.1, 0, -2 * p.2.2)
  E := fun p => (2 * p.2.1, p.2.2, 0)
  F := fun p => (0, p.1, 2 * p.2.1)
  H_add := fun u v => Prod.ext (f5_two_mul_add u.1 v.1)
    (Prod.ext f5_zero_add_zero (f5_neg_two_mul_add u.2.2 v.2.2))
  H_smul := fun r v => Prod.ext (f5_two_mul_smul r v.1)
    (Prod.ext (f5_mul_zero r) (f5_neg_two_mul_smul r v.2.2))
  E_add := fun u v => Prod.ext (f5_two_mul_add u.2.1 v.2.1)
    (Prod.ext rfl f5_zero_add_zero)
  E_smul := fun r v => Prod.ext (f5_two_mul_smul r v.2.1)
    (Prod.ext rfl (f5_mul_zero r))
  F_add := fun u v => Prod.ext f5_zero_add_zero
    (Prod.ext rfl (f5_two_mul_add u.2.1 v.2.1))
  F_smul := fun r v => Prod.ext (f5_mul_zero r)
    (Prod.ext rfl (f5_two_mul_smul r v.2.1))
  comm_HE := fun v => Prod.ext
    ((by decide : ∀ x : Fin 5, 2 * (2 * x) + -(2 * 0) = (1 + 1) * (2 * x)) v.2.1)
    (Prod.ext
      ((by decide : ∀ x : Fin 5, 0 + -(-2 * x) = (1 + 1) * x) v.2.2)
      (by decide : (-2 : Fin 5) * 0 + -0 = (1 + 1) * 0))
  comm_HF := fun v => Prod.ext
    (by decide : (2 : Fin 5) * 0 + -0 = -(1 + 1) * 0)
    (Prod.ext
      ((by decide : ∀ x : Fin 5, 0 + -(2 * x) = -(1 + 1) * x) v.1)
      ((by decide : ∀ x : Fin 5, -2 * (2 * x) + -(2 * 0) = -(1 + 1) * (2 * x)) v.2.1))
  comm_EF := fun v => Prod.ext
    ((by decide : ∀ x : Fin 5, 2 * x + -0 = 2 * x) v.1)
    (Prod.ext
      ((by decide : ∀ x : Fin 5, 2 * x + -(2 * x) = 0) v.2.1)
      ((by decide : ∀ x : Fin 5, 0 + -(2 * x) = -2 * x) v.2.2))

private abbrev sl2T : Sl2Rep f5Field where
  V := f5Vec4
  H := fun p => ((2 * p.1.1, 0), (0, -2 * p.2.2))
  E := fun p => ((p.1.2 + p.2.1, p.2.2), (p.2.2, 0))
  F := fun p => ((0, p.1.1), (p.1.1, p.1.2 + p.2.1))
  H_add := fun u v => Prod.ext
    (Prod.ext (f5_two_mul_add u.1.1 v.1.1) f5_zero_add_zero)
    (Prod.ext f5_zero_add_zero (f5_neg_two_mul_add u.2.2 v.2.2))
  H_smul := fun r v => Prod.ext
    (Prod.ext (f5_two_mul_smul r v.1.1) (f5_mul_zero r))
    (Prod.ext (f5_mul_zero r) (f5_neg_two_mul_smul r v.2.2))
  E_add := fun u v => Prod.ext
    (Prod.ext (f5_add_swap u.1.2 v.1.2 u.2.1 v.2.1) rfl)
    (Prod.ext rfl f5_zero_add_zero)
  E_smul := fun r v => Prod.ext
    (Prod.ext (f5Field.left_distrib r v.1.2 v.2.1).symm rfl)
    (Prod.ext rfl (f5_mul_zero r))
  F_add := fun u v => Prod.ext
    (Prod.ext f5_zero_add_zero rfl)
    (Prod.ext rfl (f5_add_swap u.1.2 v.1.2 u.2.1 v.2.1))
  F_smul := fun r v => Prod.ext
    (Prod.ext (f5_mul_zero r) rfl)
    (Prod.ext rfl (f5Field.left_distrib r v.1.2 v.2.1).symm)
  comm_HE := fun v => Prod.ext
    (Prod.ext
      ((by decide : ∀ x y : Fin 5, 2 * (x + y) + -(0 + 0) = (1 + 1) * (x + y)) v.1.2 v.2.1)
      ((by decide : ∀ x : Fin 5, 0 + -(-2 * x) = (1 + 1) * x) v.2.2))
    (Prod.ext
      ((by decide : ∀ x : Fin 5, 0 + -(-2 * x) = (1 + 1) * x) v.2.2)
      (by decide : (-2 : Fin 5) * 0 + -0 = (1 + 1) * 0))
  comm_HF := fun v => Prod.ext
    (Prod.ext
      (by decide : (2 : Fin 5) * 0 + -0 = -(1 + 1) * 0)
      ((by decide : ∀ x : Fin 5, 0 + -(2 * x) = -(1 + 1) * x) v.1.1))
    (Prod.ext
      ((by decide : ∀ x : Fin 5, 0 + -(2 * x) = -(1 + 1) * x) v.1.1)
      ((by decide : ∀ x y : Fin 5, -2 * (x + y) + -(0 + 0) = -(1 + 1) * (x + y)) v.1.2 v.2.1))
  comm_EF := fun v => Prod.ext
    (Prod.ext
      ((by decide : ∀ x : Fin 5, (x + x) + -0 = 2 * x) v.1.1)
      ((by decide : ∀ x y : Fin 5, (x + y) + -(x + y) = 0) v.1.2 v.2.1))
    (Prod.ext
      ((by decide : ∀ x y : Fin 5, (x + y) + -(x + y) = 0) v.1.2 v.2.1)
      ((by decide : ∀ x : Fin 5, 0 + -(x + x) = -2 * x) v.2.2))

private abbrev sl2Tens (u v : Fin 5 × Fin 5) : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) :=
  ((u.1 * v.1, u.1 * v.2), (u.2 * v.1, u.2 * v.2))

private abbrev sl2Iota (p : Fin 5 × Fin 5 × Fin 5) : (Fin 5 × Fin 5) × (Fin 5 × Fin 5) :=
  ((p.1, p.2.1), (p.2.1, p.2.2))

private theorem f5_mul_two_eq_zero (x : Fin 5) (h : (0 : Fin 5) = 2 * x) : x = 0 := by
  revert x h; decide

private theorem f5_neg_two_eq_two (x : Fin 5) (h : (-2 : Fin 5) * x = 2 * x) : x = 0 := by
  revert x h; decide

private theorem f5_mul_neg_two_eq_zero (x : Fin 5) (h : (0 : Fin 5) = -(1 + 1 : Fin 5) * x) : x = 0 := by
  revert x h; decide

private theorem f5_two_eq_neg_two (x : Fin 5) (h : (2 : Fin 5) * x = -(1 + 1 : Fin 5) * x) : x = 0 := by
  revert x h; decide

private theorem sl2_f5_witness_part4 :
    ∃ (k : KField) (V1 V2 T : Sl2Rep k)
      (tens : V1.V.Carrier → V1.V.Carrier → T.V.Carrier)
      (iota : V2.V.Carrier → T.V.Carrier)
      (ep em : V1.V.Carrier) (e2p e2m : V2.V.Carrier),
      (∀ u v, T.H (tens u v) = T.V.add (tens (V1.H u) v) (tens u (V1.H v))) ∧
      (∀ u v, T.E (tens u v) = T.V.add (tens (V1.E u) v) (tens u (V1.E v))) ∧
      (∀ u v, T.F (tens u v) = T.V.add (tens (V1.F u) v) (tens u (V1.F v))) ∧
      (∀ x y, iota x = iota y → x = y) ∧
      (∀ x, T.H (iota x) = iota (V2.H x)) ∧
      (∀ x, T.E (iota x) = iota (V2.E x)) ∧
      (∀ x, T.F (iota x) = iota (V2.F x)) ∧
      sl2IsHighest V1 k.one ep ∧
      sl2IsLowest V1 (k.neg k.one) em ∧
      sl2IsHighest V2 (k.add k.one k.one) e2p ∧
      sl2IsLowest V2 (k.neg (k.add k.one k.one)) e2m ∧
      sl2IsHighest T (k.add k.one k.one) (tens ep ep) ∧
      sl2IsLowest T (k.neg (k.add k.one k.one)) (tens em em) ∧
      tens ep ep = iota e2p ∧
      tens em em = iota e2m ∧
      IsOneDimSpanned T.V (fun v => T.H v = T.V.smul (k.add k.one k.one) v) (tens ep ep) ∧
      IsOneDimSpanned T.V (fun v => T.H v = T.V.smul (k.neg (k.add k.one k.one)) v) (tens em em) ∧
      T.H (tens ep em) = T.V.zero ∧
      T.E (tens ep em) ≠ T.V.zero ∧
      T.F (tens ep em) ≠ T.V.zero ∧
      T.H (tens em ep) = T.V.zero ∧
      (∀ c : k.Carrier, tens ep em ≠ T.V.smul c (tens em ep)) := by
  refine ⟨f5Field, sl2V1, sl2V2, sl2T, sl2Tens, sl2Iota,
    ((1 : Fin 5), (0 : Fin 5)), ((0 : Fin 5), (1 : Fin 5)),
    ((1 : Fin 5), (0 : Fin 5), (0 : Fin 5)), ((0 : Fin 5), (0 : Fin 5), (1 : Fin 5)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    exact Prod.ext
      (Prod.ext
        ((by decide : ∀ a b : Fin 5, 2 * (a * b) = a * b + a * b) u1 v1)
        ((by decide : ∀ a b : Fin 5, 0 = a * b + a * -b) u1 v2))
      (Prod.ext
        ((by decide : ∀ a b : Fin 5, 0 = -a * b + a * b) u2 v1)
        ((by decide : ∀ a b : Fin 5, -2 * (a * b) = -a * b + a * -b) u2 v2))
  · rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    exact Prod.ext
      (Prod.ext
        ((by decide : ∀ a b c d : Fin 5, a * d + b * c = b * c + a * d) u1 u2 v1 v2)
        ((by decide : ∀ a b c : Fin 5, b * c = b * c + a * 0) u1 u2 v2))
      (Prod.ext
        ((by decide : ∀ a b c : Fin 5, b * c = 0 * a + b * c) v1 u2 v2)
        ((by decide : ∀ a b : Fin 5, 0 = 0 * b + a * 0) u2 v2))
  · rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    exact Prod.ext
      (Prod.ext
        ((by decide : ∀ a b : Fin 5, 0 = 0 * b + a * 0) u1 v1)
        ((by decide : ∀ a b c : Fin 5, a * c = 0 * b + a * c) u1 v2 v1))
      (Prod.ext
        ((by decide : ∀ a b c : Fin 5, a * c = a * c + b * 0) u1 u2 v1)
        rfl)
  · rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
    exact Prod.ext (congrArg (fun p => p.1.1) h)
      (Prod.ext (congrArg (fun p => p.1.2) h) (congrArg (fun p => p.2.2) h))
  · rintro ⟨_, _, _⟩; rfl
  · rintro ⟨_, b, _⟩
    exact Prod.ext
      (Prod.ext ((by decide : ∀ x : Fin 5, x + x = 2 * x) b) rfl)
      (Prod.ext rfl rfl)
  · rintro ⟨_, b, _⟩
    exact Prod.ext
      (Prod.ext rfl rfl)
      (Prod.ext rfl ((by decide : ∀ x : Fin 5, x + x = 2 * x) b))
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · decide
  · decide
  · refine ⟨by decide, by decide, ?_⟩
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hv
    have hb : (0 : Fin 5) = 2 * b := congrArg (fun p => p.1.2) hv
    have hc : (0 : Fin 5) = 2 * c := congrArg (fun p => p.2.1) hv
    have hd : (-2 : Fin 5) * d = 2 * d := congrArg (fun p => p.2.2) hv
    rw [f5_mul_two_eq_zero b hb, f5_mul_two_eq_zero c hc, f5_neg_two_eq_two d hd]
    exact ⟨a, (by decide : ∀ x : Fin 5, ((x, (0 : Fin 5)), ((0 : Fin 5), (0 : Fin 5))) =
      sl2T.V.smul x (sl2Tens (1, 0) (1, 0))) a⟩
  · refine ⟨by decide, by decide, ?_⟩
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hv
    have ha : (2 : Fin 5) * a = -(1 + 1 : Fin 5) * a := congrArg (fun p => p.1.1) hv
    have hb : (0 : Fin 5) = -(1 + 1 : Fin 5) * b := congrArg (fun p => p.1.2) hv
    have hc : (0 : Fin 5) = -(1 + 1 : Fin 5) * c := congrArg (fun p => p.2.1) hv
    rw [f5_two_eq_neg_two a ha, f5_mul_neg_two_eq_zero b hb, f5_mul_neg_two_eq_zero c hc]
    exact ⟨d, (by decide : ∀ x : Fin 5, (((0 : Fin 5), (0 : Fin 5)), ((0 : Fin 5), x)) =
      sl2T.V.smul x (sl2Tens (0, 1) (0, 1))) d⟩
  · decide
  · decide
  · decide
  · decide
  · intro c
    revert c; decide

end Part4_Sl2F5Witness

end OMA.S_mo_21875

open OMA.S_mo_21875 in
theorem OMA.solution : type_of% @OMA.S_mo_21875.main :=
  ⟨fun k L HIdx NIdx M1 M2 TP w lam nu e1 e2 h1 h2 =>
      claim1_tensor_extreme k L HIdx NIdx M1 M2 TP w lam nu e1 e2 h1 h2,
   fun L w lam nu mu eta hmu heta hsum =>
      dominance_extreme_unique L w lam nu mu eta hmu heta hsum,
   fun L w lam nu chi1 chi2 pairs hsums hnodup hmem =>
      charConvSum_eq_one L w lam nu chi1 chi2 pairs hsums hnodup hmem,
   fun k V InSpace gen img hspan himg himg_ne =>
      claim2_unique_invertible_scalar k V InSpace gen img hspan himg himg_ne,
   sl2_f5_witness_part4⟩
