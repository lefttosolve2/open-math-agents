import OMAStatements.S_arxiv_1807_11362

-- Disproof of arxiv-1807.11362 (A Note on the Isomorphism Problem for Monomial Digraphs)
-- Counterexample: D(25; 3, 6) ≅ D(25; 3, 18) over F_25 = F_5[√2], whereas no k coprime to 24
-- satisfies 3 ≡ 3k (mod 24) and 18 ≡ 6k (mod 24).
-- Credit: @meat-daemon-404

namespace DisproofArxiv180711362

/-- Explicit finite field F_25 = F_5[t] / (t^2 - 2), represented as `ZMod 5 × ZMod 5`. -/
structure F25 where
  re : ZMod 5
  im : ZMod 5
  deriving DecidableEq

private lemma f25_ext {a b : F25} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance : Fintype F25 where
  elems := (Finset.univ : Finset (ZMod 5 × ZMod 5)).map
    ⟨fun p => ⟨p.1, p.2⟩, fun a b h => by cases a; cases b; simpa using h⟩
  complete x := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨(x.re, x.im), rfl⟩

lemma card_F25 : Fintype.card F25 = 25 := by decide

private def zeroF25 : F25 := ⟨0, 0⟩
private def oneF25 : F25 := ⟨1, 0⟩
private def addF25 (x y : F25) : F25 := ⟨x.re + y.re, x.im + y.im⟩
private def negF25 (x : F25) : F25 := ⟨-x.re, -x.im⟩
private def subF25 (x y : F25) : F25 := ⟨x.re - y.re, x.im - y.im⟩
private def mulF25 (x y : F25) : F25 :=
  ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩
private def nsmulF25 (n : ℕ) (x : F25) : F25 := ⟨(n : ZMod 5) * x.re, (n : ZMod 5) * x.im⟩
private def zsmulF25 (n : ℤ) (x : F25) : F25 := ⟨(n : ZMod 5) * x.re, (n : ZMod 5) * x.im⟩

private def inv5 (x : ZMod 5) : ZMod 5 :=
  if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 2 else if x = 4 then 4 else 0

private def invF25 (x : F25) : F25 :=
  let d := inv5 (x.re * x.re - 2 * x.im * x.im)
  ⟨d * x.re, -(d * x.im)⟩

instance : Zero F25 := ⟨zeroF25⟩
instance : One F25 := ⟨oneF25⟩
instance : Add F25 := ⟨addF25⟩
instance : Neg F25 := ⟨negF25⟩
instance : Sub F25 := ⟨subF25⟩
instance : Mul F25 := ⟨mulF25⟩
instance : NatCast F25 := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast F25 := ⟨fun n => ⟨n, 0⟩⟩
instance : Inv F25 := ⟨invF25⟩

private def powF25 : F25 → ℕ → F25
  | _, 0 => oneF25
  | x, n + 1 => mulF25 (powF25 x n) x

instance : CommRing F25 where
  add_assoc a b c := f25_ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := f25_ext (zero_add a.re) (zero_add a.im)
  add_zero a := f25_ext (add_zero a.re) (add_zero a.im)
  nsmul := nsmulF25
  nsmul_zero a := f25_ext (by change (0 : ZMod 5) * a.re = 0; ring) (by change (0 : ZMod 5) * a.im = 0; ring)
  nsmul_succ n a := f25_ext
    (by change ((n + 1 : ℕ) : ZMod 5) * a.re = (n : ZMod 5) * a.re + a.re; push_cast; ring)
    (by change ((n + 1 : ℕ) : ZMod 5) * a.im = (n : ZMod 5) * a.im + a.im; push_cast; ring)
  zsmul := zsmulF25
  zsmul_zero' a := f25_ext (by change ((0 : ℤ) : ZMod 5) * a.re = 0; ring) (by change ((0 : ℤ) : ZMod 5) * a.im = 0; ring)
  zsmul_succ' n a := f25_ext
    (by change ((n.succ : ℕ) : ZMod 5) * a.re = (n : ZMod 5) * a.re + a.re; push_cast; ring)
    (by change ((n.succ : ℕ) : ZMod 5) * a.im = (n : ZMod 5) * a.im + a.im; push_cast; ring)
  zsmul_neg' n a := f25_ext
    (by change (Int.negSucc n : ZMod 5) * a.re = -(((n + 1 : ℕ) : ZMod 5) * a.re); push_cast; ring)
    (by change (Int.negSucc n : ZMod 5) * a.im = -(((n + 1 : ℕ) : ZMod 5) * a.im); push_cast; ring)
  neg_add_cancel a := f25_ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  add_comm a b := f25_ext (add_comm a.re b.re) (add_comm a.im b.im)
  left_distrib a b c := f25_ext
    (by change a.re * (b.re + c.re) + 2 * a.im * (b.im + c.im) =
      (a.re * b.re + 2 * a.im * b.im) + (a.re * c.re + 2 * a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := f25_ext
    (by change (a.re + b.re) * c.re + 2 * (a.im + b.im) * c.im =
      (a.re * c.re + 2 * a.im * c.im) + (b.re * c.re + 2 * b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
      (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := f25_ext
    (by change 0 * a.re + 2 * 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := f25_ext
    (by change a.re * 0 + 2 * a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  mul_assoc a b c := f25_ext
    (by change (a.re * b.re + 2 * a.im * b.im) * c.re + 2 * (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re + 2 * b.im * c.im) + 2 * a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re + 2 * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + 2 * b.im * c.im); ring)
  one_mul a := f25_ext
    (by change 1 * a.re + 2 * 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := f25_ext
    (by change a.re * 1 + 2 * a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  mul_comm a b := f25_ext
    (by change a.re * b.re + 2 * a.im * b.im = b.re * a.re + 2 * b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  natCast_zero := rfl
  natCast_succ n := f25_ext (Nat.cast_succ n) (by change (0 : ZMod 5) = 0 + 0; ring)
  intCast_ofNat n := rfl
  intCast_negSucc n := f25_ext (Int.cast_negSucc n) (by change (0 : ZMod 5) = -0; ring)
  sub_eq_add_neg a b := f25_ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)

private lemma f25_mul_inv_cancel : ∀ a : F25, a ≠ zeroF25 → mulF25 a (invF25 a) = oneF25 := by
  decide

private lemma f25_inv_zero : invF25 zeroF25 = zeroF25 := by decide

instance : Field F25 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := f25_mul_inv_cancel
  inv_zero := f25_inv_zero
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

private lemma pow_eq_powF25 (x : F25) (n : ℕ) : x ^ n = powF25 x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; rfl

private def sigma (x : F25) : F25 :=
  if powF25 x 12 = ⟨4, 0⟩ then mulF25 ⟨4, 4⟩ x else x

private def sigmaInv (x : F25) : F25 :=
  if powF25 x 12 = ⟨4, 0⟩ then mulF25 ⟨1, 4⟩ x else x

private def T (z : F25) : F25 := ⟨z.re, 3 * z.im⟩
private def TInv (z : F25) : F25 := ⟨z.re, 2 * z.im⟩

private lemma sigma_left : Function.LeftInverse sigmaInv sigma := by decide
private lemma sigma_right : Function.RightInverse sigmaInv sigma := by decide
private lemma T_left : Function.LeftInverse TInv T := by decide
private lemma T_right : Function.RightInverse TInv T := by decide

private lemma T_add (a b : F25) : T (a + b) = T a + T b :=
  f25_ext rfl (by change 3 * (a.im + b.im) = 3 * a.im + 3 * b.im; ring)

private lemma T_inj : Function.Injective T := T_left.injective

private lemma sig_x_3 : ∀ x : F25, powF25 (sigma x) 3 = T (powF25 x 3) := by decide
private lemma powF25_mul (a : F25) (m n : ℕ) : powF25 a (m * n) = powF25 (powF25 a m) n := by
  rw [← pow_eq_powF25, ← pow_eq_powF25, ← pow_eq_powF25, pow_mul]

private lemma sig_y_18_aux : ∀ y : F25, powF25 (powF25 (sigma y) 6) 3 = powF25 y 6 := by decide

private lemma sig_y_18 (y : F25) : powF25 (sigma y) 18 = powF25 y 6 := by
  change powF25 (sigma y) (6 * 3) = powF25 y 6
  rw [powF25_mul]
  exact sig_y_18_aux y
private lemma y6_im_zero : ∀ y : F25, (powF25 y 6).im = 0 := by decide

private lemma T_mul_real (a b : F25) (hb : b.im = 0) :
    T (mulF25 a b) = mulF25 (T a) b := by
  apply f25_ext <;> dsimp [T, mulF25] <;> rw [hb] <;> ring

private lemma T_monomial_raw (x y : F25) :
    T (mulF25 (powF25 x 3) (powF25 y 6)) =
      mulF25 (powF25 (sigma x) 3) (powF25 (sigma y) 18) := by
  rw [sig_x_3, sig_y_18]
  exact T_mul_real (powF25 x 3) (powF25 y 6) (y6_im_zero y)

private lemma T_monomial (x y : F25) :
    T (x ^ 3 * y ^ 6) = (sigma x) ^ 3 * (sigma y) ^ 18 := by
  rw [pow_eq_powF25, pow_eq_powF25, pow_eq_powF25, pow_eq_powF25]
  change T (mulF25 (powF25 x 3) (powF25 y 6)) =
    mulF25 (powF25 (sigma x) 3) (powF25 (sigma y) 18)
  exact T_monomial_raw x y

private def sigmaEquiv : F25 ≃ F25 := ⟨sigma, sigmaInv, sigma_left, sigma_right⟩
private def TEquiv : F25 ≃ F25 := ⟨T, TInv, T_left, T_right⟩
private def isoF25 : F25 × F25 ≃ F25 × F25 := sigmaEquiv.prodCongr TEquiv

private lemma iso_iff (x y : F25 × F25) :
    OMA.S_arxiv_1807_11362.arc 3 6 x y ↔
      OMA.S_arxiv_1807_11362.arc 3 18 (isoF25 x) (isoF25 y) := by
  simp only [OMA.S_arxiv_1807_11362.arc, isoF25, sigmaEquiv, TEquiv, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, Equiv.coe_fn_mk]
  rw [← T_add, ← T_monomial x.1 y.1]
  exact T_inj.eq_iff.symm

end DisproofArxiv180711362

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1807_11362.main) := by
  intro h
  have hiff := h DisproofArxiv180711362.F25 3 6 3 18
    (by simp [DisproofArxiv180711362.card_F25])
    (by simp [DisproofArxiv180711362.card_F25])
    (by simp [DisproofArxiv180711362.card_F25])
    (by simp [DisproofArxiv180711362.card_F25])
  have hlhs : ∃ f : DisproofArxiv180711362.F25 × DisproofArxiv180711362.F25 ≃
      DisproofArxiv180711362.F25 × DisproofArxiv180711362.F25,
      ∀ x y, OMA.S_arxiv_1807_11362.arc 3 6 x y ↔
        OMA.S_arxiv_1807_11362.arc 3 18 (f x) (f y) :=
    ⟨DisproofArxiv180711362.isoF25, DisproofArxiv180711362.iso_iff⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := hiff.mp hlhs
  generalize hN : Fintype.card DisproofArxiv180711362.F25 - 1 = N at k hk1 hk2 hk3
  have hN24 : N = 24 := by rw [← hN, DisproofArxiv180711362.card_F25]
  subst hN24
  have hfalse : ¬ ∃ k : Fin 24, Nat.Coprime k.val 24 ∧
      3 ≡ k.val * 3 [MOD 24] ∧ 18 ≡ k.val * 6 [MOD 24] := by decide
  exact hfalse ⟨k, hk1, hk2, hk3⟩
