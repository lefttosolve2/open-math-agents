import OMAStatements.S_arxiv_2609_31907

/-!
Proof (Doğa Özden and Claude) of Lemma 6.9 of arXiv:2609.31907 (Buzaglo–Rogalski).

Following the paper. The ingredient it takes from Lemma 6.4(4) (checked there "directly using the
relations (or using GAP)"), that `acb`, `bac`, `cba` pairwise commute, is derived by hand from the
relations (`commXY`): both `(acb)(bac)` and `(bac)(acb)` rewrite to `babaab`, using the auxiliary
identity `b·a·a·c = c·a·a·b`; the other two pairs follow by the cyclic symmetry `a → b → c → a`.
Then, as in the paper (case `ā ∈ H̄`; the other two cases are the same up to that symmetry):
`ā` commutes with `X = ācb̄`, while `ā⁻¹Xā = c̄b̄ā` and `āXā⁻¹ = b̄āc̄`, so all three
generators of `H̄` equal `X`; conjugation by `ā, b̄, c̄` fixes `X`, so `X` is central;
`ā ∈ ⟨X⟩` is central; hence `b̄` and `c̄ = b̄⁻¹ā²` commute, all three generators are central, and
`G` is abelian.
-/

namespace OMA.P2609_31907

theorem commXY {G : Type*} [Group G] (a b c : G) (h1 : b * c = a * a) (h2 : c * a = b * b)
    (h3 : a * b = c * c) : (a * c * b) * (b * a * c) = (b * a * c) * (a * c * b) := by
  have key : b * (a * (a * c)) = c * (a * (a * b)) := by
    calc b * (a * (a * c)) = b * ((a * a) * c) := by simp only [mul_assoc]
      _ = b * ((b * c) * c) := by rw [h1]
      _ = b * (b * (c * c)) := by simp only [mul_assoc]
      _ = b * (b * (a * b)) := by rw [h3]
      _ = (b * b) * (a * b) := by simp only [mul_assoc]
      _ = (c * a) * (a * b) := by rw [h2]
      _ = c * (a * (a * b)) := by simp only [mul_assoc]
  have L : (a * c * b) * (b * a * c) = b * (a * (b * (a * (a * b)))) := by
    calc (a * c * b) * (b * a * c) = a * (c * ((b * b) * (a * c))) := by simp only [mul_assoc]
      _ = a * (c * ((c * a) * (a * c))) := by rw [h2]
      _ = a * ((c * c) * (a * (a * c))) := by simp only [mul_assoc]
      _ = a * ((a * b) * (a * (a * c))) := by rw [h3]
      _ = (a * a) * (b * (a * (a * c))) := by simp only [mul_assoc]
      _ = (b * c) * (b * (a * (a * c))) := by rw [h1]
      _ = b * (c * (b * (a * (a * c)))) := by simp only [mul_assoc]
      _ = b * (c * (c * (a * (a * b)))) := by rw [key]
      _ = b * ((c * c) * (a * (a * b))) := by simp only [mul_assoc]
      _ = b * ((a * b) * (a * (a * b))) := by rw [h3]
      _ = b * (a * (b * (a * (a * b)))) := by simp only [mul_assoc]
  have R : (b * a * c) * (a * c * b) = b * (a * (b * (a * (a * b)))) := by
    calc (b * a * c) * (a * c * b) = b * (a * ((c * a) * (c * b))) := by simp only [mul_assoc]
      _ = b * (a * ((b * b) * (c * b))) := by rw [h2]
      _ = b * (a * (b * ((b * c) * b))) := by simp only [mul_assoc]
      _ = b * (a * (b * ((a * a) * b))) := by rw [h1]
      _ = b * (a * (b * (a * (a * b)))) := by simp only [mul_assoc]
  rw [L, R]

theorem caseA {G : Type} [Group G] (a b c : G) (h1 : b * c = a * a) (h2 : c * a = b * b)
    (h3 : a * b = c * c) (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (ha : a ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G)) :
    ∀ x y : G, x * y = y * x := by
  set X := a * c * b with hX
  set Y := b * a * c with hY
  set Z := c * b * a with hZ
  have cXY : X * Y = Y * X := commXY a b c h1 h2 h3
  have cYZ : Y * Z = Z * Y := commXY b c a h2 h3 h1
  have cZX : Z * X = X * Z := commXY c a b h3 h1 h2
  have hcomm : ∀ p ∈ ({X, Y, Z} : Set G), ∀ q ∈ ({X, Y, Z} : Set G), p * q = q * p := by
    intro p hp q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | rfl | exact cXY | exact cXY.symm | exact cYZ | exact cYZ.symm | exact cZX | exact cZX.symm
  letI := Subgroup.closureCommGroupOfComm hcomm
  have hXmem : X ∈ Subgroup.closure ({X, Y, Z} : Set G) := Subgroup.subset_closure (by simp)
  have haX : a * X = X * a := by
    have := mul_comm (⟨a, ha⟩ : Subgroup.closure ({X, Y, Z} : Set G)) ⟨X, hXmem⟩
    exact congrArg Subtype.val this
  -- a⁻¹ X a = Z and a X a⁻¹ = Y
  have hZX : Z = X := by
    have : a⁻¹ * X * a = Z := by rw [hX, hZ]; group
    rw [← this, mul_assoc, ← haX]; group
  have hYX : Y = X := by
    have e : a * X * a⁻¹ = Y := by
      calc a * X * a⁻¹ = (a * a) * c * b * a⁻¹ := by rw [hX]; group
        _ = (b * c) * c * b * a⁻¹ := by rw [h1]
        _ = b * (c * c) * b * a⁻¹ := by group
        _ = b * (a * b) * b * a⁻¹ := by rw [h3]
        _ = b * a * (b * b) * a⁻¹ := by group
        _ = b * a * (c * a) * a⁻¹ := by rw [h2]
        _ = Y := by rw [hY]; group
    rw [← e, haX]; group
  -- X is central
  have hXb : b * X = X * b := by
    have : b * X * b⁻¹ = Y := by rw [hX, hY]; group
    calc b * X = b * X * b⁻¹ * b := by group
      _ = X * b := by rw [this, hYX]
  have hXc : c * X = X * c := by
    have : c * Y * c⁻¹ = Z := by rw [hY, hZ]; group
    calc c * X = c * Y * c⁻¹ * c := by rw [hYX]; group
      _ = X * c := by rw [this, hZX]
  have centOf : ∀ g : G, a * g = g * a → b * g = g * b → c * g = g * c → g ∈ Subgroup.center G := by
    intro g hga hgb hgc
    have : Subgroup.closure ({a, b, c} : Set G) ≤ Subgroup.centralizer {g} := by
      rw [Subgroup.closure_le]
      intro h hh
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      rcases hh with rfl | rfl | rfl
      · exact hga
      · exact hgb
      · exact hgc
    rw [hgen] at this
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subgroup.mem_centralizer_singleton_iff.mp (this (Subgroup.mem_top y))
  have hXcent : X ∈ Subgroup.center G := centOf X haX hXb hXc
  have hset : ({X, Y, Z} : Set G) = {X} := by rw [hYX, hZX]; simp
  rw [hset, ← Subgroup.zpowers_eq_closure] at ha
  have hacent : a ∈ Subgroup.center G := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ha
    rw [← hk]; exact Subgroup.zpow_mem _ hXcent k
  have hacomm : ∀ g : G, g * a = a * g := fun g => Subgroup.mem_center_iff.mp hacent g
  have hc : c = b⁻¹ * (a * a) := by rw [← h1]; group
  have haa : ∀ g : G, g * (a * a) = (a * a) * g := by
    intro g; rw [← mul_assoc, hacomm g, mul_assoc, hacomm g, mul_assoc]
  have hbc : b * c = c * b := by
    rw [hc, mul_assoc b⁻¹, ← haa b]; group
  have hbcent : b ∈ Subgroup.center G := centOf b (hacomm b).symm rfl hbc.symm
  have hccent : c ∈ Subgroup.center G := centOf c (hacomm c).symm hbc rfl
  have htop : (⊤ : Subgroup G) ≤ Subgroup.center G := by
    rw [← hgen, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact hacent
    · exact hbcent
    · exact hccent
  intro x y
  exact (Subgroup.mem_center_iff.mp (htop (Subgroup.mem_top y)) x)

theorem main_proof : ∀ (G : Type) [Group G] (a b c : G),
    b * c = a ^ 2 → c * a = b ^ 2 → a * b = c ^ 2 →
    Subgroup.closure ({a, b, c} : Set G) = ⊤ →
    (a ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G) ∨
      b ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G) ∨
      c ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G)) →
    ∀ x y : G, x * y = y * x := by
  intro G _ a b c h1 h2 h3 hgen hmem
  rw [pow_two] at h1 h2 h3
  have eH1 : ({b * a * c, c * b * a, a * c * b} : Set G) = {a * c * b, b * a * c, c * b * a} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have eH2 : ({c * b * a, a * c * b, b * a * c} : Set G) = {a * c * b, b * a * c, c * b * a} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have eG1 : ({b, c, a} : Set G) = {a, b, c} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have eG2 : ({c, a, b} : Set G) = {a, b, c} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rcases hmem with ha | hb | hc
  · exact caseA a b c h1 h2 h3 hgen ha
  · exact caseA b c a h2 h3 h1 (by rw [eG1]; exact hgen) (by rw [eH1]; exact hb)
  · exact caseA c a b h3 h1 h2 (by rw [eG2]; exact hgen) (by rw [eH2]; exact hc)

end OMA.P2609_31907

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31907.main := OMA.P2609_31907.main_proof
