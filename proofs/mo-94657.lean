import OMAStatements.S_mo_94657
import Mathlib

namespace OMA.P_mo_94657

open OMA.S_mo_94657

abbrev acg {A : Type} (g : AbGrp A) : AddCommGroup A :=
  { @AddGroup.ofLeftAxioms A ⟨g.add⟩ ⟨g.neg⟩ ⟨g.zero⟩ g.add_assoc g.zero_add
      (fun a => (g.add_comm (g.neg a) a).trans (g.add_neg a)) with
    add_comm := g.add_comm }

lemma hsub {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (h : ∀ a b, f (a + b) = f a + f b) (a b : A) : f (a - b) = f a - f b :=
  (AddMonoidHom.mk' f h).map_sub a b

lemma hneg {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (h : ∀ a b, f (a + b) = f a + f b) (a : A) : f (-a) = -f a :=
  (AddMonoidHom.mk' f h).map_neg a

lemma cocyc (Z1 C CStar A0 A1 A2 FuncStar : Type)
    (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
    (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    (I : Type) (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K) :
    IsCech2Cocycle gC cov D.c := by
  let iC := acg gC
  let iA0 := acg gA0
  have ca : ∀ a b : C, S.constA0 (a + b) = S.constA0 a + S.constA0 b := S.constA0_add
  have hc : ∀ i j k : I, cov.ov3 i j k →
      S.constA0 (D.c i j k) = D.f i j + D.f j k - D.f i k := D.const_c
  intro i j k l h4
  obtain ⟨hjkl, hikl, hijl, hijk⟩ := cov.ov4_faces i j k l h4
  apply S.constA0_inj
  show S.constA0 (D.c j k l + D.c i j l) = S.constA0 (D.c i k l + D.c i j k)
  rw [ca, ca, hc _ _ _ hjkl, hc _ _ _ hijl, hc _ _ _ hikl, hc _ _ _ hijk]
  abel

lemma part2 (Z1 C CStar : Type) (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
    (seq : ExpExactSeq Z1 C CStar gZ gC gCS)
    (I : Type) (cov : CechCover I) (c : I → I → I → C)
    (hc : IsCech2Cocycle gC cov c) :
    ((∃ n : I → I → I → Z1, IsCech2Cocycle gZ cov n ∧
          Cohomologous2 gC cov c (fun i j k => seq.incl (n i j k))) ↔
        IsCech2Coboundary gCS cov (fun i j k => seq.exp (c i j k))) := by
  let iZ := acg gZ
  let iC := acg gC
  let iCS := acg gCS
  have ea : ∀ a b : C, seq.exp (a + b) = seq.exp a + seq.exp b := seq.exp_add
  have ia : ∀ a b : Z1, seq.incl (a + b) = seq.incl a + seq.incl b := seq.incl_add
  have ke : ∀ x : C, seq.exp x = 0 ↔ ∃ n : Z1, x = seq.incl n := seq.ker_exact
  have hcoc : ∀ i j k l : I, cov.ov4 i j k l →
      c j k l + c i j l = c i k l + c i j k := hc
  constructor
  · rintro ⟨n, -, b, hb⟩
    have hb' : ∀ i j k : I, cov.ov3 i j k →
        c i j k - seq.incl (n i j k) = b i j + b j k - b i k := hb
    refine ⟨fun i j => seq.exp (b i j), fun i j k h => ?_⟩
    show seq.exp (c i j k) = seq.exp (b i j) + seq.exp (b j k) - seq.exp (b i k)
    have e := congrArg seq.exp (hb' i j k h)
    rw [hsub seq.exp ea, hsub seq.exp ea, ea, (ke (seq.incl (n i j k))).2 ⟨_, rfl⟩,
      sub_zero] at e
    exact e
  · rintro ⟨β, hβ⟩
    have hβ' : ∀ i j k : I, cov.ov3 i j k →
        seq.exp (c i j k) = β i j + β j k - β i k := hβ
    choose b hb using fun i j => seq.exp_surj (β i j)
    have key : ∀ i j k : I, ∃ n : Z1, cov.ov3 i j k →
        c i j k - (b i j + b j k - b i k) = seq.incl n := by
      intro i j k
      by_cases h : cov.ov3 i j k
      · have e : seq.exp (c i j k - (b i j + b j k - b i k)) = 0 := by
          rw [hsub seq.exp ea, hsub seq.exp ea, ea, hb, hb, hb, hβ' i j k h, sub_self]
        obtain ⟨n, hn⟩ := (ke _).1 e
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose n hn using key
    refine ⟨n, ?_, b, fun i j k h => ?_⟩
    · intro i j k l h4
      obtain ⟨hjkl, hikl, hijl, hijk⟩ := cov.ov4_faces i j k l h4
      apply seq.incl_inj
      show seq.incl (n j k l + n i j l) = seq.incl (n i k l + n i j k)
      rw [ia, ia, ← hn _ _ _ hjkl, ← hn _ _ _ hijl, ← hn _ _ _ hikl, ← hn _ _ _ hijk]
      have e := hcoc i j k l h4
      have e1 : c j k l - (b j k + b k l - b j l) + (c i j l - (b i j + b j l - b i l)) =
          (c j k l + c i j l) - (b j k + b k l - b j l) - (b i j + b j l - b i l) := by abel
      rw [e1, e]
      abel
    · show c i j k - seq.incl (n i j k) = b i j + b j k - b i k
      rw [← hn i j k h]
      abel

lemma part1 (Z1 C CStar A0 A1 A2 FuncStar : Type)
    (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
    (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    (I : Type) (cov : CechCover I) (K : A2)
    (D1 D2 : CechDeRhamDatum S cov K) :
    IsCech2Cocycle gC cov D1.c ∧
      Cohomologous2 gC cov D1.c D2.c ∧
      (∀ i j k : I, cov.ov3 i j k →
        sub gFS (gFS.add (S.expFunc (D1.f i j)) (S.expFunc (D1.f j k))) (S.expFunc (D1.f i k)) =
          S.constStar (S.seq.exp (D1.c i j k))) := by
  let iC := acg gC
  let iCS := acg gCS
  let iA0 := acg gA0
  let iA1 := acg gA1
  let iA2 := acg gA2
  let iFS := acg gFS
  have d0a : ∀ f g : A0, S.d0 (f + g) = S.d0 f + S.d0 g := S.d0_add
  have d1a : ∀ α β : A1, S.d1 (α + β) = S.d1 α + S.d1 β := S.d1_add
  have pc : ∀ α : A1, S.d1 α = 0 → ∃ f : A0, S.d0 f = α := S.poincare1
  have ca : ∀ a b : C, S.constA0 (a + b) = S.constA0 a + S.constA0 b := S.constA0_add
  have kd0 : ∀ f : A0, S.d0 f = 0 ↔ ∃ c : C, f = S.constA0 c := S.ker_d0
  have efa : ∀ f g : A0, S.expFunc (f + g) = S.expFunc f + S.expFunc g := S.expFunc_add
  have hc1 : ∀ i j k : I, cov.ov3 i j k →
      S.constA0 (D1.c i j k) = D1.f i j + D1.f j k - D1.f i k := D1.const_c
  have hc2 : ∀ i j k : I, cov.ov3 i j k →
      S.constA0 (D2.c i j k) = D2.f i j + D2.f j k - D2.f i k := D2.const_c
  have df1 : ∀ i j : I, S.d0 (D1.f i j) = D1.alpha j - D1.alpha i := D1.d_f
  have df2 : ∀ i j : I, S.d0 (D2.f i j) = D2.alpha j - D2.alpha i := D2.d_f
  refine ⟨cocyc _ _ _ _ _ _ _ _ _ _ _ _ _ _ S I cov K D1, ?_, ?_⟩
  · choose h hh using fun i => pc (D1.alpha i - D2.alpha i)
      (by rw [hsub S.d1 d1a, D1.d_alpha, D2.d_alpha, sub_self])
    choose b hb using fun i j => (kd0 (D1.f i j - D2.f i j - (h j - h i))).1
      (by simp only [hsub S.d0 d0a]; rw [df1, df2, hh, hh]; abel)
    refine ⟨b, fun i j k hov => ?_⟩
    apply S.constA0_inj
    show S.constA0 (D1.c i j k - D2.c i j k) = S.constA0 (b i j + b j k - b i k)
    rw [hsub S.constA0 ca, hsub S.constA0 ca, ca, ← hb i j, ← hb j k, ← hb i k,
      hc1 _ _ _ hov, hc2 _ _ _ hov]
    abel
  · intro i j k hov
    show S.expFunc (D1.f i j) + S.expFunc (D1.f j k) - S.expFunc (D1.f i k) =
      S.constStar (S.seq.exp (D1.c i j k))
    rw [← S.expFunc_const, hc1 _ _ _ hov, hsub S.expFunc efa, efa]

lemma part3 (Z1 C CStar A0 A1 A2 FuncStar : Type)
    (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
    (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    (I : Type) (cov : CechCover I) (K : A2) (D : CechDeRhamDatum S cov K) :
    Nonempty (LineBundleWithConnection S cov K) ↔
        IsCech2Coboundary gCS cov (fun i j k => S.seq.exp (D.c i j k)) := by
  let iC := acg gC
  let iCS := acg gCS
  let iA0 := acg gA0
  let iA1 := acg gA1
  let iA2 := acg gA2
  let iFS := acg gFS
  have d0a : ∀ f g : A0, S.d0 (f + g) = S.d0 f + S.d0 g := S.d0_add
  have d1a : ∀ α β : A1, S.d1 (α + β) = S.d1 α + S.d1 β := S.d1_add
  have pc : ∀ α : A1, S.d1 α = 0 → ∃ f : A0, S.d0 f = α := S.poincare1
  have csa : ∀ u v : CStar, S.constStar (u + v) = S.constStar u + S.constStar v :=
    S.constStar_add
  have efa : ∀ f g : A0, S.expFunc (f + g) = S.expFunc f + S.expFunc g := S.expFunc_add
  have dla : ∀ g h : FuncStar, S.dlog (g + h) = S.dlog g + S.dlog h := S.dlog_add
  have kdl : ∀ g : FuncStar, S.dlog g = 0 ↔ ∃ u : CStar, g = S.constStar u := S.ker_dlog
  have hc : ∀ i j k : I, cov.ov3 i j k →
      S.constA0 (D.c i j k) = D.f i j + D.f j k - D.f i k := D.const_c
  have df : ∀ i j : I, S.d0 (D.f i j) = D.alpha j - D.alpha i := D.d_f
  constructor
  · rintro ⟨L⟩
    have lg : ∀ i j k : I, cov.ov3 i j k → L.g i j + L.g j k = L.g i k := L.cocycle
    have lcc : ∀ i j : I, S.dlog (L.g i j) = L.alpha j - L.alpha i := L.conn_compat
    choose h hh using fun i => pc (L.alpha i - D.alpha i)
      (by rw [hsub S.d1 d1a, L.curv_eq, D.d_alpha, sub_self])
    choose u hu using fun i j => (kdl (L.g i j - S.expFunc (D.f i j + h j - h i))).1
      (by rw [hsub S.dlog dla, lcc, S.dlog_expFunc, hsub S.d0 d0a, d0a, df, hh, hh]; abel)
    refine ⟨fun i j => -(u i j), fun i j k hov => ?_⟩
    apply S.constStar_inj
    show S.constStar (S.seq.exp (D.c i j k)) = S.constStar (-(u i j) + -(u j k) - -(u i k))
    rw [← S.expFunc_const, hc _ _ _ hov, hsub S.constStar csa, csa]
    simp only [hneg S.constStar csa]
    rw [← hu i j, ← hu j k, ← hu i k]
    simp only [hsub S.expFunc efa, efa]
    rw [← lg i j k hov]
    abel
  · rintro ⟨β, hβ⟩
    have hβ' : ∀ i j k : I, cov.ov3 i j k →
        S.seq.exp (D.c i j k) = β i j + β j k - β i k := hβ
    refine ⟨⟨fun i j => S.expFunc (D.f i j) - S.constStar (β i j), D.alpha, ?_, ?_,
      D.d_alpha⟩⟩
    · intro i j k hov
      show (S.expFunc (D.f i j) - S.constStar (β i j)) +
          (S.expFunc (D.f j k) - S.constStar (β j k)) =
        S.expFunc (D.f i k) - S.constStar (β i k)
      have e0 := S.expFunc_const (D.c i j k)
      rw [hc _ _ _ hov, hβ' _ _ _ hov, hsub S.expFunc efa, efa, hsub S.constStar csa,
        csa] at e0
      have e1 : S.expFunc (D.f i k) = S.expFunc (D.f i j) + S.expFunc (D.f j k) -
          (S.constStar (β i j) + S.constStar (β j k) - S.constStar (β i k)) := by
        rw [← e0]
        abel
      rw [e1]
      abel
    · intro i j
      show S.dlog (S.expFunc (D.f i j) - S.constStar (β i j)) = D.alpha j - D.alpha i
      rw [hsub S.dlog dla, S.dlog_expFunc, (kdl (S.constStar (β i j))).2 ⟨_, rfl⟩, sub_zero]
      exact df i j

lemma part4 (Z1 C CStar A0 A1 A2 FuncStar : Type)
    (gZ : AbGrp Z1) (gC : AbGrp C) (gCS : AbGrp CStar)
    (gA0 : AbGrp A0) (gA1 : AbGrp A1) (gA2 : AbGrp A2) (gFS : AbGrp FuncStar)
    (S : WeilKostantSetup Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS)
    (I : Type) (cov : CechCover I) (K : A2)
    (L1 L2 : LineBundleWithConnection S cov K) :
    ∃ (h : I → A0) (z : I → I → CStar),
        IsCech1Cocycle gCS cov z ∧
        (∀ i : I, L2.alpha i = gA1.add (L1.alpha i) (S.d0 (h i))) ∧
        (∀ i j : I, L2.g i j =
          gFS.add (L1.g i j) (gFS.add (S.expFunc (sub gA0 (h j) (h i))) (S.constStar (z i j)))) := by
  let iC := acg gC
  let iCS := acg gCS
  let iA0 := acg gA0
  let iA1 := acg gA1
  let iA2 := acg gA2
  let iFS := acg gFS
  have d0a : ∀ f g : A0, S.d0 (f + g) = S.d0 f + S.d0 g := S.d0_add
  have d1a : ∀ α β : A1, S.d1 (α + β) = S.d1 α + S.d1 β := S.d1_add
  have pc : ∀ α : A1, S.d1 α = 0 → ∃ f : A0, S.d0 f = α := S.poincare1
  have csa : ∀ u v : CStar, S.constStar (u + v) = S.constStar u + S.constStar v :=
    S.constStar_add
  have efa : ∀ f g : A0, S.expFunc (f + g) = S.expFunc f + S.expFunc g := S.expFunc_add
  have dla : ∀ g h : FuncStar, S.dlog (g + h) = S.dlog g + S.dlog h := S.dlog_add
  have kdl : ∀ g : FuncStar, S.dlog g = 0 ↔ ∃ u : CStar, g = S.constStar u := S.ker_dlog
  have lg1 : ∀ i j k : I, cov.ov3 i j k → L1.g i j + L1.g j k = L1.g i k := L1.cocycle
  have lg2 : ∀ i j k : I, cov.ov3 i j k → L2.g i j + L2.g j k = L2.g i k := L2.cocycle
  have lcc1 : ∀ i j : I, S.dlog (L1.g i j) = L1.alpha j - L1.alpha i := L1.conn_compat
  have lcc2 : ∀ i j : I, S.dlog (L2.g i j) = L2.alpha j - L2.alpha i := L2.conn_compat
  choose h hh using fun i => pc (L2.alpha i - L1.alpha i)
    (by rw [hsub S.d1 d1a, L2.curv_eq, L1.curv_eq, sub_self])
  choose z hz using fun i j => (kdl (L2.g i j - L1.g i j - S.expFunc (h j - h i))).1
    (by
      simp only [hsub S.dlog dla]
      rw [lcc2, lcc1, S.dlog_expFunc, hsub S.d0 d0a, hh, hh]
      abel)
  refine ⟨h, z, ?_, ?_, ?_⟩
  · intro i j k hov
    apply S.constStar_inj
    show S.constStar (z i j + z j k) = S.constStar (z i k)
    rw [csa, ← hz i j, ← hz j k, ← hz i k]
    simp only [hsub S.expFunc efa]
    rw [← lg2 i j k hov, ← lg1 i j k hov]
    abel
  · intro i
    show L2.alpha i = L1.alpha i + S.d0 (h i)
    rw [hh]
    abel
  · intro i j
    show L2.g i j = L1.g i j + (S.expFunc (h j - h i) + S.constStar (z i j))
    rw [← hz i j]
    abel

lemma p5a : ∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
    IsCech2Cocycle intAbGrp s2Cover n ∧
    Cohomologous2 intAbGrp s2Cover s2IntegralCocycle
      (fun i j k => mod2ExpSeq.incl (n i j k)) := by
  refine ⟨fun i j k => if i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2 then 1 else 0,
    fun i j k l h => False.elim h, fun _ _ => 0, fun i j k _ => ?_⟩
  show s2IntegralCocycle i j k + -(2 * (if i.1 = 0 ∧ j.1 = 1 ∧ k.1 = 2 then 1 else 0)) =
    (0 : Int) + 0 + -0
  unfold s2IntegralCocycle
  split_ifs <;> norm_num

lemma p5b : IsCech2Coboundary boolAbGrp s2Cover
    (fun i j k => mod2ExpSeq.exp (s2IntegralCocycle i j k)) := by
  refine ⟨fun _ _ => false, fun i j k _ => ?_⟩
  show decide (s2IntegralCocycle i j k % 2 ≠ 0) = xor (xor false false) false
  unfold s2IntegralCocycle
  split_ifs <;> decide

lemma p5c : ¬ IsCech2Coboundary boolAbGrp s2Cover
    (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) := by
  rintro ⟨b, hb⟩
  have key : ∀ p q r s t u : Bool, true = xor (xor p q) r → false = xor (xor p s) t →
      false = xor (xor r u) t → false = xor (xor q u) s → False := by decide
  have h012 : true = xor (xor (b 0 1) (b 1 2)) (b 0 2) :=
    hb 0 1 2 (rfl : s2FaceBool 0 1 2 = true)
  have h013 : false = xor (xor (b 0 1) (b 1 3)) (b 0 3) :=
    hb 0 1 3 (rfl : s2FaceBool 0 1 3 = true)
  have h023 : false = xor (xor (b 0 2) (b 2 3)) (b 0 3) :=
    hb 0 2 3 (rfl : s2FaceBool 0 2 3 = true)
  have h123 : false = xor (xor (b 1 2) (b 2 3)) (b 1 3) :=
    hb 1 2 3 (rfl : s2FaceBool 1 2 3 = true)
  exact key (b 0 1) (b 1 2) (b 0 2) (b 1 3) (b 0 3) (b 2 3) h012 h013 h023 h123

lemma p5d : ¬ (∃ n : Fin 4 → Fin 4 → Fin 4 → Int,
    IsCech2Cocycle intAbGrp s2Cover n ∧
    Cohomologous2 intAbGrp s2Cover s2NonIntegralCocycle
      (fun i j k => mod2ExpSeq.incl (n i j k))) := by
  rintro ⟨n, -, b, hb⟩
  have h012 : (1 : Int) + -(2 * n 0 1 2) = b 0 1 + b 1 2 + -(b 0 2) :=
    hb 0 1 2 (rfl : s2FaceBool 0 1 2 = true)
  have h013 : (0 : Int) + -(2 * n 0 1 3) = b 0 1 + b 1 3 + -(b 0 3) :=
    hb 0 1 3 (rfl : s2FaceBool 0 1 3 = true)
  have h023 : (0 : Int) + -(2 * n 0 2 3) = b 0 2 + b 2 3 + -(b 0 3) :=
    hb 0 2 3 (rfl : s2FaceBool 0 2 3 = true)
  have h123 : (0 : Int) + -(2 * n 1 2 3) = b 1 2 + b 2 3 + -(b 1 3) :=
    hb 1 2 3 (rfl : s2FaceBool 1 2 3 = true)
  omega

end OMA.P_mo_94657

/-- Transport each elementary abelian group to a Mathlib `AddCommGroup`, then every part is a
diagram chase (Poincare lemma, kernels of `d0`/`dlog`/`exp`, injectivity of the constant maps);
the S^2 witnesses are a Bool case check and a parity argument on the four faces. -/
theorem OMA.solution : type_of% @OMA.S_mo_94657.main := by
  refine ⟨OMA.P_mo_94657.part1, ?_, ?_, OMA.P_mo_94657.part4, OMA.P_mo_94657.p5a,
    OMA.P_mo_94657.p5b, OMA.P_mo_94657.p5c, OMA.P_mo_94657.p5d⟩
  · intro Z1 C CStar gZ gC gCS seq I cov c hc
    exact OMA.P_mo_94657.part2 Z1 C CStar gZ gC gCS seq I cov c hc
  · intro Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS S I cov K D
    have A := OMA.P_mo_94657.part3 Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS S I
      cov K D
    have B := OMA.P_mo_94657.part2 Z1 C CStar gZ gC gCS S.seq I cov D.c
      (OMA.P_mo_94657.cocyc Z1 C CStar A0 A1 A2 FuncStar gZ gC gCS gA0 gA1 gA2 gFS S I cov K D)
    exact ⟨A.trans B.symm, A⟩
