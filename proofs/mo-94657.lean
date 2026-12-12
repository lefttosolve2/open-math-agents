import OMAStatements.S_mo_94657

/-!
# Proof of MathOverflow 94657: Weil-Kostant Integrality Result as Stated by Brylinski
-/

namespace OMA.P_mo_94657

open OMA.S_mo_94657
open Classical

/-! ### Section 1: Elementary `AbGrp` and homomorphism lemmas -/

private theorem add_zero {A : Type} (gA : AbGrp A) (a : A) : gA.add a gA.zero = a := by
  rw [gA.add_comm, gA.zero_add]

private theorem neg_add {A : Type} (gA : AbGrp A) (a : A) : gA.add (gA.neg a) a = gA.zero := by
  rw [gA.add_comm, gA.add_neg]

private theorem add_left_cancel {A : Type} (gA : AbGrp A) (a b c : A)
    (h : gA.add a b = gA.add a c) : b = c := by
  have h1 := congrArg (fun x => gA.add (gA.neg a) x) h
  rw [← gA.add_assoc, ← gA.add_assoc, neg_add, gA.zero_add, gA.zero_add] at h1
  exact h1

private theorem neg_zero {A : Type} (gA : AbGrp A) : gA.neg gA.zero = gA.zero := by
  apply add_left_cancel gA gA.zero
  rw [gA.add_neg, gA.zero_add]

private theorem neg_neg {A : Type} (gA : AbGrp A) (a : A) : gA.neg (gA.neg a) = a := by
  apply add_left_cancel gA (gA.neg a)
  rw [gA.add_neg, neg_add]

private theorem neg_add_distrib {A : Type} (gA : AbGrp A) (a b : A) :
    gA.neg (gA.add a b) = gA.add (gA.neg a) (gA.neg b) := by
  apply add_left_cancel gA (gA.add a b)
  rw [gA.add_neg, gA.add_assoc, ← gA.add_assoc b (gA.neg a) (gA.neg b),
      gA.add_comm b (gA.neg a), gA.add_assoc (gA.neg a) b (gA.neg b),
      gA.add_neg, add_zero, gA.add_neg]

private theorem sub_self {A : Type} (gA : AbGrp A) (a : A) : sub gA a a = gA.zero :=
  gA.add_neg a

private theorem sub_zero {A : Type} (gA : AbGrp A) (a : A) : sub gA a gA.zero = a := by
  dsimp [sub]; rw [neg_zero, add_zero]

private theorem sub_eq_zero_iff {A : Type} (gA : AbGrp A) (a b : A) :
    sub gA a b = gA.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => gA.add x b) h
    dsimp [sub] at h1
    rw [gA.add_assoc, neg_add, add_zero, gA.zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

private theorem add_sub_cancel_right {A : Type} (gA : AbGrp A) (a b : A) :
    gA.add (sub gA a b) b = a := by
  dsimp [sub]; rw [gA.add_assoc, neg_add, add_zero]

private theorem sub_add_cancel_left {A : Type} (gA : AbGrp A) (a b : A) :
    gA.add b (sub gA a b) = a := by
  rw [gA.add_comm, add_sub_cancel_right]

private theorem hom_zero {A B : Type} (gA : AbGrp A) (gB : AbGrp B) (f : A → B)
    (hf : ∀ x y, f (gA.add x y) = gB.add (f x) (f y)) : f gA.zero = gB.zero := by
  apply add_left_cancel gB (f gA.zero)
  rw [← hf, gA.zero_add, add_zero]

private theorem hom_neg {A B : Type} (gA : AbGrp A) (gB : AbGrp B) (f : A → B)
    (hf : ∀ x y, f (gA.add x y) = gB.add (f x) (f y)) (x : A) :
    f (gA.neg x) = gB.neg (f x) := by
  apply add_left_cancel gB (f x)
  rw [← hf, gA.add_neg, gB.add_neg, hom_zero gA gB f hf]

private theorem hom_sub {A B : Type} (gA : AbGrp A) (gB : AbGrp B) (f : A → B)
    (hf : ∀ x y, f (gA.add x y) = gB.add (f x) (f y)) (x y : A) :
    f (sub gA x y) = sub gB (f x) (f y) := by
  dsimp [sub]; rw [hf, hom_neg gA gB f hf]

private theorem sub_sub_sub {A : Type} (gA : AbGrp A) (a b c d : A) :
    sub gA (sub gA a b) (sub gA c d) = sub gA (sub gA a c) (sub gA b d) := by
  dsimp [sub]
  rw [neg_add_distrib, neg_add_distrib, neg_neg]
  have : Std.Associative gA.add := ⟨gA.add_assoc⟩
  have : Std.Commutative gA.add := ⟨gA.add_comm⟩
  ac_rfl

private theorem sub_add_sub_eq_add_sub_add {A : Type} (gA : AbGrp A) (a b c d : A) :
    gA.add (sub gA a b) (sub gA c d) = sub gA (gA.add a c) (gA.add b d) := by
  dsimp [sub]
  rw [neg_add_distrib]
  have : Std.Associative gA.add := ⟨gA.add_assoc⟩
  have : Std.Commutative gA.add := ⟨gA.add_comm⟩
  ac_rfl

private theorem cech_d1_d0 {A : Type} (gA : AbGrp A) (a b c : A) :
    sub gA (gA.add (sub gA b a) (sub gA c b)) (sub gA c a) = gA.zero := by
  have : Std.Associative gA.add := ⟨gA.add_assoc⟩
  have : Std.Commutative gA.add := ⟨gA.add_comm⟩
  dsimp [sub]
  rw [neg_add_distrib, neg_neg]
  have h1 : gA.add (gA.add (gA.add b (gA.neg a)) (gA.add c (gA.neg b))) (gA.add (gA.neg c) a) =
      gA.add (gA.add (gA.add a (gA.neg a)) (gA.add b (gA.neg b))) (gA.add c (gA.neg c)) := by
    ac_rfl
  rw [h1, gA.add_neg, gA.add_neg, gA.add_neg, gA.zero_add, gA.zero_add]

private theorem cech_d2_d1 {A : Type} (gA : AbGrp A) (x_ij x_jk x_ik x_kl x_il x_jl : A) :
    gA.add (sub gA (gA.add x_jk x_kl) x_jl) (sub gA (gA.add x_ij x_jl) x_il) =
      gA.add (sub gA (gA.add x_ik x_kl) x_il) (sub gA (gA.add x_ij x_jk) x_ik) := by
  have : Std.Associative gA.add := ⟨gA.add_assoc⟩
  have : Std.Commutative gA.add := ⟨gA.add_comm⟩
  dsimp [sub]
  have hL : gA.add (gA.add (gA.add x_jk x_kl) (gA.neg x_jl)) (gA.add (gA.add x_ij x_jl) (gA.neg x_il)) =
      gA.add (gA.add (gA.add x_ij x_jk) (gA.add x_kl (gA.neg x_il))) (gA.add x_jl (gA.neg x_jl)) := by
    ac_rfl
  have hR : gA.add (gA.add (gA.add x_ik x_kl) (gA.neg x_il)) (gA.add (gA.add x_ij x_jk) (gA.neg x_ik)) =
      gA.add (gA.add (gA.add x_ij x_jk) (gA.add x_kl (gA.neg x_il))) (gA.add x_ik (gA.neg x_ik)) := by
    ac_rfl
  rw [hL, hR, gA.add_neg, gA.add_neg]

private theorem sub_cech_d1 {A : Type} (gA : AbGrp A) (a1 b1 c1 a2 b2 c2 : A) :
    sub gA (sub gA (gA.add a1 b1) c1) (sub gA (gA.add a2 b2) c2) =
      sub gA (gA.add (sub gA a1 a2) (sub gA b1 b2)) (sub gA c1 c2) := by
  have : Std.Associative gA.add := ⟨gA.add_assoc⟩
  have : Std.Commutative gA.add := ⟨gA.add_comm⟩
  dsimp [sub]
  rw [neg_add_distrib, neg_add_distrib, neg_add_distrib, neg_neg]
  ac_rfl

/-! ### Section 2: Part 1 — Čech-de Rham cocycle, independence, and factorization -/

private theorem cdr_is_cocycle {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K) :
    IsCech2Cocycle gC cov D.c := by
  intro i j k l hov4
  obtain ⟨hjkl, hikl, hijl, hijk⟩ := cov.ov4_faces i j k l hov4
  apply S.constA0_inj
  rw [S.constA0_add, S.constA0_add, D.const_c _ _ _ hjkl, D.const_c _ _ _ hijl,
      D.const_c _ _ _ hikl, D.const_c _ _ _ hijk]
  exact cech_d2_d1 gA0 (D.f i j) (D.f j k) (D.f i k) (D.f k l) (D.f i l) (D.f j l)

private theorem cdr_cohomologous {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) (D1 D2 : CechDeRhamDatum S cov K) :
    Cohomologous2 gC cov D1.c D2.c := by
  have hd_alpha : ∀ i : I, S.d1 (sub gA1 (D1.alpha i) (D2.alpha i)) = gA2.zero := by
    intro i
    rw [hom_sub gA1 gA2 S.d1 S.d1_add, D1.d_alpha i, D2.d_alpha i, sub_self]
  let h : I → A0 := fun i => Classical.choose (S.poincare1 _ (hd_alpha i))
  have hh : ∀ i : I, S.d0 (h i) = sub gA1 (D1.alpha i) (D2.alpha i) :=
    fun i => Classical.choose_spec (S.poincare1 _ (hd_alpha i))
  have hd_f : ∀ i j : I,
      S.d0 (sub gA0 (sub gA0 (D1.f i j) (D2.f i j)) (sub gA0 (h j) (h i))) = gA1.zero := by
    intro i j
    rw [hom_sub gA0 gA1 S.d0 S.d0_add, hom_sub gA0 gA1 S.d0 S.d0_add, hom_sub gA0 gA1 S.d0 S.d0_add]
    rw [D1.d_f i j, D2.d_f i j, hh j, hh i,
        sub_sub_sub gA1 (D1.alpha j) (D1.alpha i) (D2.alpha j) (D2.alpha i), sub_self]
  let b : I → I → C := fun i j => Classical.choose ((S.ker_d0 _).mp (hd_f i j))
  have hb : ∀ i j : I,
      sub gA0 (sub gA0 (D1.f i j) (D2.f i j)) (sub gA0 (h j) (h i)) = S.constA0 (b i j) :=
    fun i j => Classical.choose_spec ((S.ker_d0 _).mp (hd_f i j))
  refine ⟨b, fun i j k hov => ?_⟩
  apply S.constA0_inj
  rw [hom_sub gC gA0 S.constA0 S.constA0_add, hom_sub gC gA0 S.constA0 S.constA0_add,
      S.constA0_add, D1.const_c _ _ _ hov, D2.const_c _ _ _ hov]
  rw [← hb i j, ← hb j k, ← hb i k]
  rw [sub_cech_d1 gA0,
      ← sub_cech_d1 gA0 (sub gA0 (D1.f i j) (D2.f i j)) (sub gA0 (D1.f j k) (D2.f j k))
        (sub gA0 (D1.f i k) (D2.f i k)) (sub gA0 (h j) (h i)) (sub gA0 (h k) (h j)) (sub gA0 (h k) (h i)),
      cech_d1_d0 gA0 (h i) (h j) (h k), sub_zero]

private theorem cdr_exp_factor {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K) :
    ∀ i j k : I, cov.ov3 i j k →
      sub gFS (gFS.add (S.expFunc (D.f i j)) (S.expFunc (D.f j k))) (S.expFunc (D.f i k)) =
        S.constStar (S.seq.exp (D.c i j k)) := by
  intro i j k hov
  rw [← S.expFunc_const, D.const_c i j k hov, hom_sub gA0 gFS S.expFunc S.expFunc_add, S.expFunc_add]

private theorem part1 :
    ∀ (Z1 C CStar A0 A1 A2 FuncStar : Type)
        (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
        (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
        (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
        (I : Type) (cov : CechCover I) (K : A2)
        (D1 D2 : CechDeRhamDatum S cov K),
      IsCech2Cocycle gC cov D1.c ∧
      Cohomologous2 gC cov D1.c D2.c ∧
      (∀ i j k : I, cov.ov3 i j k →
        sub gFS (gFS.add (S.expFunc (D1.f i j)) (S.expFunc (D1.f j k))) (S.expFunc (D1.f i k)) =
          S.constStar (S.seq.exp (D1.c i j k))) := by
  intro Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS S I cov K D1 D2
  exact ⟨cdr_is_cocycle S cov K D1, cdr_cohomologous S cov K D1 D2, cdr_exp_factor S cov K D1⟩

/-! ### Section 3: Part 2 — Exactness of `0 -> Z(1) -> C --exp--> C* -> 0` on `H^2` -/

private theorem part2 :
    ∀ (Z1 C CStar : Type) (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
        (seq : ExpExactSeq Z1 C CStar gZ gC gCS)
        (I : Type) (cov : CechCover I) (c : I → I → I → C),
      IsCech2Cocycle gC cov c →
      ((∃ n : I → I → I → Z1, IsCech2Cocycle gZ cov n ∧
          Cohomologous2 gC cov c (fun i j k => seq.incl (n i j k))) ↔
        IsCech2Coboundary gCS cov (fun i j k => seq.exp (c i j k))) := by
  intro Z1 C CStar gZ gC gCS seq I cov c hc
  constructor
  · rintro ⟨n, _, b, hb⟩
    refine ⟨fun i j => seq.exp (b i j), fun i j k hov => ?_⟩
    have h1 := congrArg seq.exp (hb i j k hov)
    rw [hom_sub gC gCS seq.exp seq.exp_add, hom_sub gC gCS seq.exp seq.exp_add, seq.exp_add] at h1
    have hker : seq.exp (seq.incl (n i j k)) = gCS.zero := (seq.ker_exact _).mpr ⟨n i j k, rfl⟩
    rw [hker, sub_zero] at h1
    exact h1
  · rintro ⟨u, hu⟩
    dsimp only at hu
    let b : I → I → C := fun i j => Classical.choose (seq.exp_surj (u i j))
    have hb : ∀ i j : I, seq.exp (b i j) = u i j :=
      fun i j => Classical.choose_spec (seq.exp_surj (u i j))
    have hker : ∀ i j k : I, cov.ov3 i j k →
        seq.exp (sub gC (c i j k) (sub gC (gC.add (b i j) (b j k)) (b i k))) = gCS.zero := by
      intro i j k hov
      rw [hom_sub gC gCS seq.exp seq.exp_add, hom_sub gC gCS seq.exp seq.exp_add,
          seq.exp_add, hb i j, hb j k, hb i k, hu i j k hov, sub_self]
    let n : I → I → I → Z1 := fun i j k =>
      if h : cov.ov3 i j k then
        Classical.choose ((seq.ker_exact _).mp (hker i j k h))
      else gZ.zero
    have hn : ∀ i j k : I, cov.ov3 i j k →
        sub gC (c i j k) (sub gC (gC.add (b i j) (b j k)) (b i k)) = seq.incl (n i j k) := by
      intro i j k hov
      dsimp [n]
      rw [dif_pos hov]
      exact Classical.choose_spec ((seq.ker_exact _).mp (hker i j k hov))
    have hn_coc : IsCech2Cocycle gZ cov n := by
      intro i j k l hov4
      obtain ⟨hjkl, hikl, hijl, hijk⟩ := cov.ov4_faces i j k l hov4
      apply seq.incl_inj
      rw [seq.incl_add, seq.incl_add, ← hn _ _ _ hjkl, ← hn _ _ _ hijl,
          ← hn _ _ _ hikl, ← hn _ _ _ hijk]
      rw [sub_add_sub_eq_add_sub_add gC (c j k l), sub_add_sub_eq_add_sub_add gC (c i k l),
          hc i j k l hov4, cech_d2_d1 gC (b i j) (b j k) (b i k) (b k l) (b i l) (b j l)]
    refine ⟨n, hn_coc, b, fun i j k hov => ?_⟩
    have h1 := hn i j k hov
    apply add_left_cancel gC (seq.incl (n i j k))
    rw [sub_add_cancel_left]
    apply add_left_cancel gC (sub gC (gC.add (b i j) (b j k)) (b i k))
    have : Std.Associative gC.add := ⟨gC.add_assoc⟩
    have : Std.Commutative gC.add := ⟨gC.add_comm⟩
    have h2 : gC.add (sub gC (gC.add (b i j) (b j k)) (b i k)) (seq.incl (n i j k)) = c i j k := by
      rw [← h1, sub_add_cancel_left]
    rw [gC.add_comm (sub gC (gC.add (b i j) (b j k)) (b i k)) (c i j k)]
    rw [← gC.add_assoc, h2, gC.add_comm]

/-! ### Section 4: Part 3 — Weil-Kostant Integrality Equivalence (Brylinski Theorem 2.2.15) -/

private theorem wk_iff_exp_cob {Z1 C CStar A0 A1 A2 FuncStar : Type}
    {gZ : AbGrp Z1} {gC : AbGrp C} {gCS : AbGrp CStar}
    {gA0 : AbGrp A0} {gA1 : AbGrp A1} {gA2 : AbGrp A2} {gFS : AbGrp FuncStar}
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    {I : Type} (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K) :
    Nonempty (LineBundleWithConnection S cov K) ↔
      IsCech2Coboundary gCS cov (fun i j k => S.seq.exp (D.c i j k)) := by
  constructor
  · rintro ⟨L⟩
    let fL : I → I → A0 := fun i j => Classical.choose (S.expFunc_surj (L.g i j))
    have hfL : ∀ i j : I, S.expFunc (fL i j) = L.g i j :=
      fun i j => Classical.choose_spec (S.expFunc_surj (L.g i j))
    have hdfL : ∀ i j : I, S.d0 (fL i j) = sub gA1 (L.alpha j) (L.alpha i) := by
      intro i j
      rw [← S.dlog_expFunc, hfL i j, L.conn_compat i j]
    have hd_tri : ∀ i j k : I, S.d0 (sub gA0 (gA0.add (fL i j) (fL j k)) (fL i k)) = gA1.zero := by
      intro i j k
      rw [hom_sub gA0 gA1 S.d0 S.d0_add, S.d0_add, hdfL i j, hdfL j k, hdfL i k]
      exact cech_d1_d0 gA1 (L.alpha i) (L.alpha j) (L.alpha k)
    let cL : I → I → I → C := fun i j k => Classical.choose ((S.ker_d0 _).mp (hd_tri i j k))
    have hcL : ∀ i j k : I, sub gA0 (gA0.add (fL i j) (fL j k)) (fL i k) = S.constA0 (cL i j k) :=
      fun i j k => Classical.choose_spec ((S.ker_d0 _).mp (hd_tri i j k))
    let DL : CechDeRhamDatum S cov K := {
      alpha := L.alpha
      d_alpha := L.curv_eq
      f := fL
      d_f := hdfL
      c := cL
      const_c := fun i j k _ => (hcL i j k).symm
    }
    have hexp_cL : ∀ i j k : I, cov.ov3 i j k → S.seq.exp (cL i j k) = gCS.zero := by
      intro i j k hov
      apply S.constStar_inj
      rw [← S.expFunc_const, ← hcL i j k, hom_sub gA0 gFS S.expFunc S.expFunc_add,
          S.expFunc_add, hfL i j, hfL j k, hfL i k, L.cocycle i j k hov, sub_self]
      exact (hom_zero gCS gFS S.constStar S.constStar_add).symm
    obtain ⟨b, hb⟩ := cdr_cohomologous S cov K D DL
    refine ⟨fun i j => S.seq.exp (b i j), fun i j k hov => ?_⟩
    have h1 := congrArg S.seq.exp (hb i j k hov)
    rw [hom_sub gC gCS S.seq.exp S.seq.exp_add, hom_sub gC gCS S.seq.exp S.seq.exp_add,
        S.seq.exp_add, hexp_cL i j k hov, sub_zero] at h1
    exact h1
  · rintro ⟨u, hu⟩
    have hdlog_const : ∀ v : CStar, S.dlog (S.constStar v) = gA1.zero :=
      fun v => (S.ker_dlog _).mpr ⟨v, rfl⟩
    refine ⟨{
      g := fun i j => sub gFS (S.expFunc (D.f i j)) (S.constStar (u i j))
      alpha := D.alpha
      cocycle := fun i j k hov => by
        apply (sub_eq_zero_iff gFS _ _).mp
        rw [sub_add_sub_eq_add_sub_add, sub_sub_sub,
            cdr_exp_factor S cov K D i j k hov,
            ← S.constStar_add, ← hom_sub gCS gFS S.constStar S.constStar_add,
            ← hu i j k hov, sub_self]
      conn_compat := fun i j => by
        rw [hom_sub gFS gA1 S.dlog S.dlog_add, S.dlog_expFunc, hdlog_const, sub_zero, D.d_f i j]
      curv_eq := D.d_alpha
    }⟩

private theorem part3 :
    ∀ (Z1 C CStar A0 A1 A2 FuncStar : Type)
        (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
        (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
        (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
        (I : Type) (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K),
      (Nonempty (LineBundleWithConnection S cov K) ↔
        (∃ n : I → I → I → Z1, IsCech2Cocycle gZ cov n ∧
          Cohomologous2 gC cov D.c (fun i j k => S.seq.incl (n i j k)))) ∧
      (Nonempty (LineBundleWithConnection S cov K) ↔
        IsCech2Coboundary gCS cov (fun i j k => S.seq.exp (D.c i j k))) := by
  intro Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS S I cov K D
  have h1 := wk_iff_exp_cob S cov K D
  have h2 := part2 Z1 C CStar gZ gC gCS S.seq I cov D.c (cdr_is_cocycle S cov K D)
  exact ⟨h1.trans h2.symm, h1⟩

/-! ### Section 5: Part 4 — Flat line bundle classification by `H^1(cov, C*)` -/

private theorem part4 :
    ∀ (Z1 C CStar A0 A1 A2 FuncStar : Type)
        (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
        (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
        (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
        (I : Type) (cov : CechCover I) (K : A2)
        (L1 L2 : LineBundleWithConnection S cov K),
      ∃ (h : I → A0) (z : I → I → CStar),
        IsCech1Cocycle gCS cov z ∧
        (∀ i : I, L2.alpha i = gA1.add (L1.alpha i) (S.d0 (h i))) ∧
        (∀ i j : I, L2.g i j =
          gFS.add (L1.g i j) (gFS.add (S.expFunc (sub gA0 (h j) (h i))) (S.constStar (z i j)))) := by
  intro Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS S I cov K L1 L2
  have hd_alpha : ∀ i : I, S.d1 (sub gA1 (L2.alpha i) (L1.alpha i)) = gA2.zero := by
    intro i
    rw [hom_sub gA1 gA2 S.d1 S.d1_add, L2.curv_eq i, L1.curv_eq i, sub_self]
  let h : I → A0 := fun i => Classical.choose (S.poincare1 _ (hd_alpha i))
  have hh : ∀ i : I, S.d0 (h i) = sub gA1 (L2.alpha i) (L1.alpha i) :=
    fun i => Classical.choose_spec (S.poincare1 _ (hd_alpha i))
  let w : I → I → FuncStar := fun i j =>
    sub gFS (sub gFS (L2.g i j) (L1.g i j)) (S.expFunc (sub gA0 (h j) (h i)))
  have hdw : ∀ i j : I, S.dlog (w i j) = gA1.zero := by
    intro i j
    dsimp [w]
    rw [hom_sub gFS gA1 S.dlog S.dlog_add, hom_sub gFS gA1 S.dlog S.dlog_add,
        S.dlog_expFunc, hom_sub gA0 gA1 S.d0 S.d0_add,
        L2.conn_compat i j, L1.conn_compat i j, hh j, hh i,
        sub_sub_sub gA1 (L2.alpha j) (L2.alpha i) (L1.alpha j) (L1.alpha i), sub_self]
  let z : I → I → CStar := fun i j => Classical.choose ((S.ker_dlog _).mp (hdw i j))
  have hz : ∀ i j : I, w i j = S.constStar (z i j) :=
    fun i j => Classical.choose_spec ((S.ker_dlog _).mp (hdw i j))
  refine ⟨h, z, ?_, ?_, ?_⟩
  · intro i j k hov
    apply S.constStar_inj
    rw [S.constStar_add, ← hz i j, ← hz j k, ← hz i k]
    dsimp [w]
    rw [sub_add_sub_eq_add_sub_add, sub_add_sub_eq_add_sub_add,
        L2.cocycle i j k hov, L1.cocycle i j k hov, ← S.expFunc_add]
    congr 2
    have hsum : gA0.add (sub gA0 (h j) (h i)) (sub gA0 (h k) (h j)) = sub gA0 (h k) (h i) := by
      exact (sub_eq_zero_iff gA0 _ _).mp (cech_d1_d0 gA0 (h i) (h j) (h k))
    exact hsum
  · intro i
    rw [hh i, sub_add_cancel_left]
  · intro i j
    rw [← hz i j]
    dsimp [w]
    rw [sub_add_cancel_left, sub_add_cancel_left]

/-! ### Section 6: Part 5 — Concrete `S^2` (`∂Δ^3`) witnesses -/

private def xor4Faces (f : Fin 4 → Fin 4 → Fin 4 → Bool) : Bool :=
  xor (f 0 1 2) (xor (f 0 1 3) (xor (f 0 2 3) (f 1 2 3)))

private theorem coboundary_xor4Faces (u : Fin 4 → Fin 4 → Bool) :
    xor4Faces (fun i j k => xor (xor (u i j) (u j k)) (u i k)) = false := by
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  let p (a b : Fin 4) : Bool := xor (u a b) (u a b)
  have hp : ∀ a b : Fin 4, p a b = false := fun a b => Bool.xor_self (u a b)
  have hac : xor4Faces (fun i j k => xor (xor (u i j) (u j k)) (u i k)) =
      xor (p 0 1) (xor (p 0 2) (xor (p 0 3) (xor (p 1 2) (xor (p 1 3) (p 2 3))))) := by
    dsimp [xor4Faces, p]
    ac_rfl
  rw [hac]
  simp only [hp, Bool.xor_false]

private theorem part5 :
    (∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
      IsCech2Cocycle intAbGrp s2Cover n ∧
      Cohomologous2 intAbGrp s2Cover s2IntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k))) ∧
    IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2IntegralCocycle i j k)) ∧
    ¬ IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) ∧
    ¬ (∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
      IsCech2Cocycle intAbGrp s2Cover n ∧
      Cohomologous2 intAbGrp s2Cover s2NonIntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k))) := by
  have h_int : ∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
      IsCech2Cocycle intAbGrp s2Cover n ∧
      Cohomologous2 intAbGrp s2Cover s2IntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k)) := by
    refine ⟨fun i j k => if i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2 then 1 else 0,
      fun _ _ _ _ h => False.elim h, fun _ _ => 0, fun i j k _ => ?_⟩
    dsimp [s2IntegralCocycle, mod2ExpSeq, sub, intAbGrp]
    split <;> rfl
  have h_int_cob : IsCech2Coboundary boolAbGrp s2Cover
      (fun i j k => mod2ExpSeq.exp (s2IntegralCocycle i j k)) := by
    refine ⟨fun _ _ => false, fun i j k _ => ?_⟩
    dsimp [s2IntegralCocycle, mod2ExpSeq, sub, boolAbGrp]
    split <;> rfl
  have h_non_cob : ¬ IsCech2Coboundary boolAbGrp s2Cover
      (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) := by
    rintro ⟨u, hu⟩
    dsimp only at hu
    have hL : xor4Faces (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) = true := rfl
    have hEq : xor4Faces (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) =
        xor4Faces (fun i j k => xor (xor (u i j) (u j k)) (u i k)) := by
      dsimp [xor4Faces]
      rw [hu 0 1 2 rfl, hu 0 1 3 rfl, hu 0 2 3 rfl, hu 1 2 3 rfl]
      rfl
    rw [hL, coboundary_xor4Faces] at hEq
    cases hEq
  have h_non_int : ¬ (∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
      IsCech2Cocycle intAbGrp s2Cover n ∧
      Cohomologous2 intAbGrp s2Cover s2NonIntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k))) := by
    intro h
    have hcoc : IsCech2Cocycle intAbGrp s2Cover s2NonIntegralCocycle :=
      fun _ _ _ _ h4 => False.elim h4
    exact h_non_cob ((part2 Int Int Bool intAbGrp intAbGrp boolAbGrp mod2ExpSeq (Fin 4) s2Cover
      s2NonIntegralCocycle hcoc).mp h)
  exact ⟨h_int, h_int_cob, h_non_cob, h_non_int⟩

end OMA.P_mo_94657

theorem OMA.solution : type_of% @OMA.S_mo_94657.main := by
  exact ⟨OMA.P_mo_94657.part1, OMA.P_mo_94657.part2, OMA.P_mo_94657.part3,
         OMA.P_mo_94657.part4, OMA.P_mo_94657.part5⟩
