import OMAReductions.R_arxiv_1806_07720_R1_H2_R2

-- Step arxiv-1806.07720.R1.H2.R2.H1: hypothesis H1 of reduction arxiv-1806.07720.R1.H2.R2
-- Credit: @para1lel
-- H1 := ∀ k : ℕ, 3 ≤ k → RamseyProp k 4 4 ((k-1)*4+1)

/-
Gyárfás and Raeisi, The Ramsey number of loose triangles and quadrangles
in hypergraphs, Remark 3, Lemma 7 and Theorem 9, https://doi.org/10.37236/2346.
The last step below uses the odd graph on the unused vertices to combine
Corollary 8 and Theorem 9. The reduction is due to @pRizz.
-/

open Finset OMA.S_arxiv_1806_07720

namespace LooseSquare

variable {N k : ℕ}

private theorem take_set {S : Finset (Fin N)} {r : ℕ} (h : r ≤ S.card) :
    ∃ A ⊆ S, A.card = r := by
  obtain ⟨A, hA⟩ := powersetCard_nonempty.mpr h
  exact ⟨A, mem_powersetCard.mp hA⟩

-- Two different colors on a uniform layer imply a change across a single exchange.
private theorem exchange {S A B : Finset (Fin N)} {r : ℕ} {c : Finset (Fin N) → Bool}
    (ha : A ⊆ S) (hb : B ⊆ S) (na : A.card = r) (nb : B.card = r) (h : c A ≠ c B) :
    ∃ E ⊆ S, ∃ x ∈ S, ∃ y ∈ S, E.card + 1 = r ∧ x ∉ E ∧ y ∉ E ∧ x ≠ y ∧
      c (insert x E) ≠ c (insert y E) := by
  let F := (S.powersetCard r).filter fun T => c T ≠ c B
  have hF : A ∈ F := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ha, na⟩, h⟩
  obtain ⟨T, ht, hm⟩ := exists_max_image F (fun T => (T ∩ B).card) ⟨A, hF⟩
  obtain ⟨ht', hne⟩ := mem_filter.mp ht
  obtain ⟨hs, nt⟩ := mem_powersetCard.mp ht'
  obtain ⟨x, hx, hxb⟩ := not_subset.mp (show ¬T ⊆ B from fun he =>
    hne (congrArg c (eq_of_subset_of_card_le he (by omega))))
  obtain ⟨y, hy, hyt⟩ := not_subset.mp (show ¬B ⊆ T from fun he =>
    hne (congrArg c (eq_of_subset_of_card_le he (by omega)).symm))
  let E := T.erase x
  have nE : E.card + 1 = r := by
    have := card_pos.mpr (show T.Nonempty from ⟨x, hx⟩)
    rw [show E = _ by rfl, card_erase_of_mem hx]
    omega
  have es : E ⊆ S := (erase_subset _ _).trans hs
  have yE : y ∉ E := fun h => hyt (erase_subset _ _ h)
  refine ⟨E, es, x, hs hx, y, hb hy, nE, notMem_erase _ _, yE, fun e => hxb (e ▸ hy), ?_⟩
  intro he
  rw [show insert x E = T from insert_erase hx] at he
  have hmem : insert y E ∈ F := mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset (hb hy) es, (card_insert_of_notMem yE).trans nE⟩, he ▸ hne⟩
  apply (not_lt.mpr (hm _ hmem))
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · exact ⟨y, mem_inter.mpr ⟨mem_insert_self _ _, hy⟩, fun h => hyt (mem_inter.mp h).1⟩
  · intro z hz
    obtain ⟨hzt, hzb⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨fun eq => hxb (eq ▸ hzb), hzt⟩), hzb⟩

-- Number each block with its incoming intersection first.
private theorem blocks (col : Finset (Fin N) → Bool) (b : Bool)
    (d : ℕ) (hd : 0 < d) (U : Fin 4 → Finset (Fin N)) (v : Fin 4 → Fin N)
    (hu : ∀ i, (U i).card = d) (hv : ∀ i, v i ∈ U i)
    (sep : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hc : ∀ i, col (insert (v (i + 1)) (U i)) = b) :
    HasCycle N (d + 1) 4 col b := by
  let z : Fin d := ⟨0, hd⟩
  let e (i : Fin 4) := (U i).equivFinOfCardEq (hu i)
  let g (i : Fin 4) := (Equiv.swap z (e i ⟨v i, hv i⟩)).trans (e i).symm
  have head (i : Fin 4) : (g i z).val = v i := by simp [g]
  let f (a : ℕ) : Fin N := (g ⟨a / d % 4, by omega⟩ ⟨a % d, Nat.mod_lt _ hd⟩).val
  refine ⟨f, ?_, ?_⟩
  · intro a ha q hq he
    change a < (d + 1 - 1) * 4 at ha
    change q < (d + 1 - 1) * 4 at hq
    let i : Fin 4 := ⟨a / d % 4, by omega⟩
    let j : Fin 4 := ⟨q / d % 4, by omega⟩
    have ij : i = j := by
      by_contra h
      have h1 : f a ∈ U i := (g i _).property
      have h2 : f q ∈ U j := (g j _).property
      exact disjoint_left.mp (sep _ _ h) (he ▸ h1) h2
    have hdiv : a / d = q / d := by
      have hval : a / d % 4 = q / d % 4 := congrArg Fin.val ij
      rwa [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hd).mpr (by omega : a < 4*d)),
        Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hd).mpr (by omega : q < 4*d))] at hval
    have hmod : a % d = q % d := by
      change (g i ⟨a % d, Nat.mod_lt _ hd⟩).val = (g j ⟨q % d, Nat.mod_lt _ hd⟩).val at he
      rw [ij] at he
      exact congrArg Fin.val ((g j).injective (Subtype.ext he))
    exact (Nat.div_add_mod a d).symm.trans (by rw [hdiv, hmod, Nat.div_add_mod])
  · intro a ha
    let i : Fin 4 := ⟨a, ha⟩
    have at_block (j : ℕ) (hj : j < d) :
        f ((a * d + j) % (d * 4)) = (g i ⟨j, hj⟩).val := by
      have hlt : a * d + j < d * 4 := by
        have := Nat.mul_le_mul_right d (show a + 1 ≤ 4 by omega)
        rw [Nat.add_mul] at this
        omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mul_comm a d]
      have hi : (⟨(d*a+j)/d%4, by omega⟩ : Fin 4) = i := by
        apply Fin.ext
        change (d*a+j)/d%4 = a
        rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mod_eq_of_lt ha]
      unfold f
      rw [hi]
      simp [Nat.mod_eq_of_lt hj]
    have all : (range d).image (fun j => f ((a*d+j) % (d*4))) = U i := by
      ext w
      constructor
      · intro h
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        rw [at_block j (mem_range.mp hj)]
        exact Subtype.property _
      · intro h
        obtain ⟨j, hj⟩ := (g i).surjective ⟨w, h⟩
        exact mem_image.mpr ⟨j.val, mem_range.mpr j.isLt,
          (at_block _ j.isLt).trans (congrArg Subtype.val hj)⟩
    have next : f ((a * d + d) % (d * 4)) = v (i + 1) := by
      rw [← Nat.succ_mul]
      have hm : (a+1)*d % (d*4) = (a+1)%4*d := by
        rw [Nat.mul_comm d 4, Nat.mul_mod_mul_right]
      rw [hm]
      have hj : (i + 1).val = (a + 1) % 4 := rfl
      rw [← hj]
      have hi : (⟨(i+1).val*d/d%4, by omega⟩ : Fin 4) = i + 1 := by
        apply Fin.ext
        exact (congrArg (· % 4) (Nat.mul_div_cancel (i+1).val hd)).trans (Nat.mod_eq_of_lt (i+1).isLt)
      unfold f
      rw [hi]
      simpa [z] using head (i+1)
    rw [Nat.add_sub_cancel, range_add_one, image_insert, all, next]
    exact hc i

private def One (A B : Finset (Fin N)) := ∃ x, A ∩ B = {x}

private def Avoid (k : ℕ) (c : Finset (Fin N) → Bool) := ∀ b, ¬ HasCycle N k 4 c b

variable {c : Finset (Fin N) → Bool}

private theorem square (hk : 3 ≤ k) (avoid : Avoid k c)
    {A B P Q : Finset (Fin N)} (nA : A.card = k) (nB : B.card = k)
    (nP : P.card = k) (nQ : Q.card = k) (hab : Disjoint A B) (hpq : Disjoint P Q)
    (hap : One A P) (haq : One A Q) (hbp : One B P) (hbq : One B Q)
    {b : Bool} (ha : c A = b) (hb : c B = b) (hp : c P = b) (hq : c Q = b) : False := by
  obtain ⟨x, hx⟩ := haq
  obtain ⟨y, hy⟩ := hap
  obtain ⟨z, hz⟩ := hbp
  obtain ⟨w, hw⟩ := hbq
  have mem {S T : Finset (Fin N)} {v : Fin N} (h : S ∩ T = {v}) : v ∈ S ∧ v ∈ T :=
    mem_inter.mp (by rw [h]; exact mem_singleton_self _)
  have sep {S T : Finset (Fin N)} {v u : Fin N} (h : S ∩ T = {v}) :
      Disjoint (S.erase v) (T.erase u) := by
    apply disjoint_left.mpr
    intro a ha ht
    have hh := mem_inter.mpr (And.intro (mem_erase.mp ha).2 (mem_erase.mp ht).2)
    rw [h, mem_singleton] at hh
    exact (mem_erase.mp ha).1 hh
  have h01 : Disjoint (A.erase y) (P.erase z) := sep hy
  have h12 : Disjoint (P.erase z) (B.erase w) := sep (by rw [inter_comm, hz])
  have h23 : Disjoint (B.erase w) (Q.erase x) := sep hw
  have h30 : Disjoint (Q.erase x) (A.erase y) := sep (by rw [inter_comm, hx])
  have h02 : Disjoint (A.erase y) (B.erase w) := hab.mono (erase_subset _ _) (erase_subset _ _)
  have h13 : Disjoint (P.erase z) (Q.erase x) := hpq.mono (erase_subset _ _) (erase_subset _ _)
  have xy : x ≠ y := fun e => disjoint_left.mp hpq (mem hy).2 (e ▸ (mem hx).2)
  have yz : y ≠ z := fun e => disjoint_left.mp hab (mem hy).1 (e ▸ (mem hz).1)
  have zw : z ≠ w := fun e => disjoint_left.mp hpq (mem hz).2 (e ▸ (mem hw).2)
  have wx : w ≠ x := fun e => disjoint_left.mp hab (mem hx).1 (e ▸ (mem hw).1)
  apply avoid b
  have h := blocks c b (k-1) (by omega) ![A.erase y, P.erase z, B.erase w, Q.erase x]
    ![x, y, z, w]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  apply h
  · intro i
    fin_cases i <;> simp [card_erase_of_mem, (mem hx).2, (mem hy).1, (mem hz).2,
      (mem hw).1, nA, nP, nB, nQ]
  · intro i
    fin_cases i <;> simp [xy, yz, zw, wx, (mem hx).1, (mem hy).2, (mem hz).1, (mem hw).2]
  · intro i j hne
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | assumption | apply Disjoint.symm; assumption
  · intro i
    fin_cases i
    · exact (congrArg c (insert_erase (mem hy).1)).trans ha
    · exact (congrArg c (insert_erase (mem hz).2)).trans hp
    · exact (congrArg c (insert_erase (mem hw).1)).trans hb
    · exact (congrArg c (insert_erase (mem hx).2)).trans hq

-- There is no two-coloring of the r-sets of 2r+1 points in which disjoint
-- sets receive different colors. Adjacent r-sets have a common neighbor.
private theorem odd_graph {S : Finset (Fin N)} {r : ℕ} (n : S.card = 2*r+1)
    (c : Finset (Fin N) → Bool)
    (h : ∀ X ⊆ S, X.card = r → ∀ Y ⊆ S, Y.card = r → Disjoint X Y → c X ≠ c Y) : False := by
  obtain ⟨A, ha, na⟩ := take_set (show r ≤ S.card by omega)
  obtain ⟨B, hb, nb⟩ := take_set (show r ≤ (S \ A).card by rw [card_sdiff_of_subset ha]; omega)
  have hbs := hb.trans sdiff_subset
  obtain ⟨E, he, x, hx, y, hy, ne, xe, ye, _, diff⟩ :=
    exchange ha hbs na nb (h A ha na B hbs nb (disjoint_sdiff.mono_right hb))
  let T := insert x (insert y E)
  have ts : T ⊆ S := insert_subset hx (insert_subset hy he)
  have nt : T.card ≤ r+1 := (card_insert_le _ _).trans (by rw [card_insert_of_notMem ye, ne])
  obtain ⟨Z, hz, nz⟩ := take_set (show r ≤ (S \ T).card by rw [card_sdiff_of_subset ts]; omega)
  have zt : Disjoint T Z := disjoint_sdiff.mono_right hz
  have zs := hz.trans sdiff_subset
  have hxz := h _ (insert_subset hx he) ((card_insert_of_notMem xe).trans ne) Z zs nz
    (zt.mono_left (show insert x E ⊆ T by unfold T; grind))
  have hyz := h _ (insert_subset hy he) ((card_insert_of_notMem ye).trans ne) Z zs nz
    (zt.mono_left (subset_insert _ _))
  exact diff ((Bool.eq_not_of_ne hxz).trans (Bool.eq_not_of_ne hyz).symm)

private def Mixed (k : ℕ) (c : Finset (Fin N) → Bool) (S : Finset (Fin N)) :=
  ∃ A ⊆ S, ∃ B ⊆ S, A.card = k ∧ B.card = k ∧ c A ≠ c B

private theorem mixed_all (hk : 3 ≤ k) (hn : N = (k-1)*4+1) (avoid : Avoid k c) :
    Mixed k c univ := by
  by_contra h
  obtain ⟨A, ha, na⟩ := take_set (show k ≤ (univ : Finset (Fin N)).card by simp; omega)
  let f (x : ℕ) : Fin N := ⟨x%N, Nat.mod_lt _ (by omega)⟩
  have inj : Set.InjOn f (Set.Iio ((k-1)*4)) := by
    intro a ha b hb eq
    have he : a % N = b % N := congrArg Fin.val eq
    simp only [Set.mem_Iio] at ha hb
    rwa [Nat.mod_eq_of_lt (by omega : a < N), Nat.mod_eq_of_lt (by omega : b < N)] at he
  apply avoid (c A)
  refine ⟨f, inj, ?_⟩
  intro i _
  by_contra he
  apply h
  refine ⟨_, subset_univ _, A, ha, ?_, na, he⟩
  rw [card_image_of_injOn, card_range]
  intro x hx y hy hxy
  simp only [mem_coe, mem_range] at hx hy
  have hp : 0 < (k-1)*4 := by omega
  have hmod := inj (Set.mem_Iio.mpr (Nat.mod_lt _ hp)) (Set.mem_Iio.mpr (Nat.mod_lt _ hp)) hxy
  exact (Nat.ModEq.add_left_cancel' (i*(k-1)) (show i*(k-1)+x ≡ i*(k-1)+y [MOD (k-1)*4] from hmod)).eq_of_lt_of_lt
    (by omega) (by omega)

-- A mixed pair reduced by one exchange. Its two ends encode the two colors.
private structure Pair (k : ℕ) (c : Finset (Fin N) → Bool) where
  core : Finset (Fin N)
  x : Fin N
  y : Fin N
  n : core.card + 1 = k
  ex : x ∉ core
  ey : y ∉ core
  xy : x ≠ y
  diff : c (insert x core) ≠ c (insert y core)

namespace Pair

variable (P : Pair k c)

private def support := insert P.x (insert P.y P.core)

private theorem size : P.support.card = k+1 := by
  rw [support, card_insert_of_notMem (by simp [P.xy, P.ex]), card_insert_of_notMem P.ey, P.n]

private theorem core_sub : P.core ⊆ P.support := (subset_insert _ _).trans (subset_insert _ _)

private theorem extract {S : Finset (Fin N)} (h : Mixed k c S) : ∃ P : Pair k c, P.support ⊆ S := by
  obtain ⟨A, ha, B, hb, na, nb, hne⟩ := h
  obtain ⟨E, he, x, hx, y, hy, n, ex, ey, xy, diff⟩ := exchange ha hb na nb hne
  exact ⟨⟨E, x, y, n, ex, ey, xy, diff⟩, insert_subset hx (insert_subset hy he)⟩

private def ends : Finset (Fin N) := {P.x, P.y}

private theorem ends_sub : P.ends ⊆ P.support := by simp [ends, support]

private theorem ends_card : P.ends.card = 2 := by simp [ends, P.xy]

private theorem ends_away {a : Fin N} (ha : a ∈ P.core) : a ∉ P.ends := by
  simp only [ends, mem_insert, mem_singleton, not_or]
  exact ⟨fun h => P.ex (h ▸ ha), fun h => P.ey (h ▸ ha)⟩

private theorem edge (b : Bool) : ∃ E ⊆ P.support,
    E.card = k ∧ c E = b ∧ P.core ⊆ E ∧ One E P.ends := by
  have hempty : P.core ∩ P.ends = ∅ := disjoint_iff_inter_eq_empty.mp
    (disjoint_left.mpr fun _ h => P.ends_away h)
  by_cases h : c (insert P.x P.core) = b
  · refine ⟨insert P.x P.core, insert_subset (mem_insert_self _ _) P.core_sub,
      (card_insert_of_notMem P.ex).trans P.n, h, subset_insert _ _, P.x, ?_⟩
    rw [insert_inter_of_mem (by simp [ends] : P.x ∈ P.ends), hempty]
    rfl
  · have he := (Bool.eq_not_of_ne P.diff).symm.trans (Bool.eq_not_of_ne h)
    refine ⟨insert P.y P.core, subset_insert _ _, (card_insert_of_notMem P.ey).trans P.n,
      by simpa using congrArg Bool.not he, subset_insert _ _, P.y, ?_⟩
    rw [insert_inter_of_mem (by simp [ends] : P.y ∈ P.ends), hempty]
    rfl

end Pair

private theorem one_add {S A B : Finset (Fin N)} (h : One S A) (d : Disjoint S B) :
    One S (A ∪ B) := by
  unfold One at *
  rwa [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp d, union_empty]

private theorem one_single {S : Finset (Fin N)} {x : Fin N} (h : x ∈ S) : One S {x} :=
  ⟨x, by simp [h]⟩

-- A connector meets both edges in either mixed pair in exactly one vertex.
private def Link (P Q : Pair k c) (U : Finset (Fin N)) := U.card = k ∧
    (∀ A ⊆ P.support, P.core ⊆ A → One A P.ends → One A U) ∧
    (∀ B ⊆ Q.support, Q.core ⊆ B → One B Q.ends → One B U)

private theorem link_pair {P Q : Pair k c} {X Y T : Finset (Fin N)}
    (h : Disjoint P.support Q.support) (hx : X ⊆ P.support) (hy : Y ⊆ Q.support)
    (hX : ∀ A ⊆ P.support, P.core ⊆ A → One A P.ends → One A X)
    (hY : ∀ B ⊆ Q.support, Q.core ⊆ B → One B Q.ends → One B Y)
    (ht : Disjoint (P.support ∪ Q.support) T) (n : X.card + Y.card + T.card = k) :
    Link P Q (X ∪ Y ∪ T) := by
  obtain ⟨htp, htq⟩ := disjoint_union_left.mp ht
  refine ⟨?_, fun A ha hp he => one_add (one_add (hX A ha hp he) (h.mono ha hy)) (htp.mono_left ha), ?_⟩
  · rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨htp.mono_left hx, htq.mono_left hy⟩),
      card_union_of_disjoint (h.mono hx hy), n]
  · intro B hb hq he
    rw [union_comm X Y]
    exact one_add (one_add (hY B hb hq he) (h.symm.mono hb hx)) (htq.mono_left hb)

private theorem diff_links (hk : 3 ≤ k) (avoid : Avoid k c) {P Q : Pair k c}
    (h : Disjoint P.support Q.support) {U V : Finset (Fin N)}
    (hu : Link P Q U) (hv : Link P Q V) (d : Disjoint U V) : c U ≠ c V := by
  intro he
  obtain ⟨A, ha, na, ca, pa, ea⟩ := P.edge (c V)
  obtain ⟨B, hb, nb, cb, pb, eb⟩ := Q.edge (c V)
  exact square hk avoid na nb hu.1 hv.1 (h.mono ha hb) d
    (hu.2.1 A ha pa ea) (hv.2.1 A ha pa ea) (hu.2.2 B hb pb eb) (hv.2.2 B hb pb eb)
    ca cb he rfl

private theorem attach {S X Y U V : Finset (Fin N)} (hx : X ⊆ S) (hy : Y ⊆ S)
    (hu : Disjoint S U) (hv : Disjoint S V) (h : Disjoint X Y) (d : Disjoint U V) :
    Disjoint (X ∪ U) (Y ∪ V) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h, hv.mono_left hx⟩,
    disjoint_union_right.mpr ⟨(hu.mono_left hy).symm, d⟩⟩

private theorem two_core (hk : 3 ≤ k) (P : Pair k c) :
    ∃ a ∈ P.core, ∃ b ∈ P.core, a ≠ b := by
  have := P.n
  exact one_lt_card.mp (by omega)

private theorem separated (hk : 3 ≤ k) (hn : N = (k-1)*4+1) (avoid : Avoid k c)
    (P Q : Pair k c) (h : Disjoint P.support Q.support) : False := by
  obtain ⟨a, ha, a', ha', aa⟩ := two_core hk P
  obtain ⟨b, hb, b', hb', bb⟩ := two_core hk Q
  let S := P.support ∪ Q.support
  let W := Sᶜ
  have n : W.card = 2*(k-3)+1 := by
    rw [show W = _ by rfl, card_compl, Fintype.card_fin, show S = _ by rfl,
      card_union_of_disjoint h, P.size, Q.size]
    omega
  have away {X : Finset (Fin N)} (hx : X ⊆ W) : Disjoint S X :=
    disjoint_left.mpr (fun _ hs hx' => mem_compl.mp (hx hx') hs)
  let A := P.ends ∪ {b}
  let B := {a} ∪ Q.ends
  let C : Finset (Fin N) := {a'} ∪ {b'}
  have hA : A ⊆ S := union_subset_union P.ends_sub (singleton_subset_iff.mpr (Q.core_sub hb))
  have hB : B ⊆ S := union_subset_union (singleton_subset_iff.mpr (P.core_sub ha)) Q.ends_sub
  have hC : C ⊆ S := union_subset_union (singleton_subset_iff.mpr (P.core_sub ha'))
    (singleton_subset_iff.mpr (Q.core_sub hb'))
  have combine {L L' R R' : Finset (Fin N)} (hl : L ⊆ P.support) (hl' : L' ⊆ P.support)
      (hr : R ⊆ Q.support) (hr' : R' ⊆ Q.support) (dl : Disjoint L L') (dr : Disjoint R R') :
      Disjoint (L ∪ R) (L' ∪ R') := attach hl hl' (h.mono_right hr) (h.mono_right hr') dl dr
  have ab : Disjoint A B := combine P.ends_sub (singleton_subset_iff.mpr (P.core_sub ha))
    (singleton_subset_iff.mpr (Q.core_sub hb)) Q.ends_sub
    (by simp [P.ends_away ha]) (by simp [Q.ends_away hb])
  have ac : Disjoint A C := combine P.ends_sub (singleton_subset_iff.mpr (P.core_sub ha'))
    (singleton_subset_iff.mpr (Q.core_sub hb)) (singleton_subset_iff.mpr (Q.core_sub hb'))
    (by simp [P.ends_away ha']) (by simp [bb])
  have bc : Disjoint B C := combine (singleton_subset_iff.mpr (P.core_sub ha))
    (singleton_subset_iff.mpr (P.core_sub ha')) Q.ends_sub (singleton_subset_iff.mpr (Q.core_sub hb'))
    (by simp [aa]) (by simp [Q.ends_away hb'])
  have left (X : Finset (Fin N)) (hx : X ⊆ W) (nx : X.card = k-3) : Link P Q (A ∪ X) :=
    link_pair h P.ends_sub (singleton_subset_iff.mpr (Q.core_sub hb))
      (fun _ _ _ e => e) (fun _ _ t _ => one_single (t hb)) (away hx)
      (by rw [P.ends_card, card_singleton, nx]; omega)
  have right (X : Finset (Fin N)) (hx : X ⊆ W) (nx : X.card = k-3) : Link P Q (B ∪ X) :=
    link_pair h (singleton_subset_iff.mpr (P.core_sub ha)) Q.ends_sub
      (fun _ _ t _ => one_single (t ha)) (fun _ _ _ e => e) (away hx)
      (by rw [Q.ends_card, card_singleton, nx]; omega)
  apply odd_graph n (fun X => c (A ∪ X))
  intro X hx nx Y hy ny d
  -- For a fixed Y the links A ∪ Y and B ∪ Y have the same color,
  -- since the link C ∪ (W \ Y) is disjoint from both.
  have ht : Disjoint S (W \ Y) := away sdiff_subset
  have aux : Link P Q (C ∪ (W \ Y)) :=
    link_pair h (singleton_subset_iff.mpr (P.core_sub ha')) (singleton_subset_iff.mpr (Q.core_sub hb'))
      (fun _ _ t _ => one_single (t ha')) (fun _ _ t _ => one_single (t hb')) ht
      (by rw [card_singleton, card_singleton, card_sdiff_of_subset hy, n, ny]; omega)
  have ca := diff_links hk avoid h (left Y hy ny) aux (attach hA hC (away hy) ht ac disjoint_sdiff)
  have cb := diff_links hk avoid h (right Y hy ny) aux (attach hB hC (away hy) ht bc disjoint_sdiff)
  have same := (Bool.eq_not_of_ne ca).trans (Bool.eq_not_of_ne cb).symm
  exact fun e => diff_links hk avoid h (left X hx nx) (right Y hy ny)
    (attach hA hB (away hx) (away hy) ab d) (e.trans same)

-- Extracting a mixed pair on each of two disjoint supports is now impossible.
private def Rigid (k : ℕ) (c : Finset (Fin N) → Bool) :=
  ∀ {A B C D : Finset (Fin N)}, A.card = k → B.card = k → C.card = k → D.card = k →
    Disjoint (A ∪ B) (C ∪ D) → c A ≠ c B → c C = c D

private theorem rigid (hk : 3 ≤ k) (hn : N = (k-1)*4+1) (avoid : Avoid k c) : Rigid k c := by
  intro A B C D na nb nc nd d ab
  by_contra cd
  obtain ⟨P, hp⟩ := Pair.extract (show Mixed k c (A ∪ B) from
    ⟨A, subset_union_left, B, subset_union_right, na, nb, ab⟩)
  obtain ⟨Q, hq⟩ := Pair.extract (show Mixed k c (C ∪ D) from
    ⟨C, subset_union_left, D, subset_union_right, nc, nd, cd⟩)
  exact separated hk hn avoid P Q (d.mono hp hq)

-- Write R and B for the initial red and blue edges. The vertex x is the
-- red end. U,V are disjoint (k-1)-sets outside both edges. A vertex of B
-- that makes V red forces x to make U blue, by rigidity against B.
private theorem forced (rig : Rigid k c) {B U V : Finset (Fin N)} {x z w : Fin N}
    (nb : B.card = k) (nu : U.card + 1 = k) (nv : V.card + 1 = k)
    (bu : Disjoint B U) (bv : Disjoint B V) (uv : Disjoint U V)
    (xb : x ∉ B) (xu : x ∉ U) (xv : x ∉ V) (zb : z ∈ B)
    (wb : w ∉ B) (wu : w ∉ U) (wv : w ∉ V)
    (hw : c (insert w U) = c B) (hz : c (insert z V) ≠ c B) : c (insert x U) = c B := by
  have zv := disjoint_left.mp bv zb
  have zu := disjoint_left.mp bu zb
  have zx : z ≠ x := fun e => xb (e ▸ zb)
  have zw : z ≠ w := fun e => wb (e ▸ zb)
  have d : Disjoint (insert z V ∪ B) (insert x U ∪ insert w U) := by
    simp only [disjoint_union_left]
    simp only [disjoint_union_right]
    simp only [disjoint_insert_left]
    simp only [disjoint_insert_right, mem_insert, not_or]
    exact ⟨⟨⟨⟨zx, zu⟩, xv, uv.symm⟩, ⟨⟨zw, zu⟩, wv, uv.symm⟩⟩, ⟨⟨xb, bu⟩, wb, bu⟩⟩
  exact (rig ((card_insert_of_notMem zv).trans nv) nb ((card_insert_of_notMem xu).trans nu)
    ((card_insert_of_notMem wu).trans nu) d hz).trans hw

-- The blue end y must give blue on V. Otherwise x gives blue on U,
-- and the original red edge and that extension form a second mixed pair.
private theorem blue_end (rig : Rigid k c) {R B U V : Finset (Fin N)} {x y w : Fin N}
    (nr : R.card = k) (nb : B.card = k) (nu : U.card + 1 = k) (nv : V.card + 1 = k)
    (bu : Disjoint B U) (bv : Disjoint B V) (uv : Disjoint U V) (rv : Disjoint R V)
    (xb : x ∉ B) (xu : x ∉ U) (xv : x ∉ V) (yb : y ∈ B) (yr : y ∉ R)
    (wb : w ∉ B) (wr : w ∉ R) (wu : w ∉ U) (wv : w ∉ V) (xw : x ≠ w)
    (hw : c (insert w U) = c B) (hw' : c (insert w V) = c B) (rb : c R ≠ c B) :
    c (insert y V) = c B := by
  by_contra hy
  have hx := forced rig nb nu nv bu bv uv xb xu xv yb wb wu wv hw hy
  have yu := disjoint_left.mp bu yb
  have yv := disjoint_left.mp bv yb
  have xy : x ≠ y := fun e => xb (e ▸ yb)
  have d : Disjoint (R ∪ insert x U) (insert y V ∪ insert w V) := by
    simp only [disjoint_union_left]
    simp only [disjoint_union_right]
    simp only [disjoint_insert_left]
    simp only [disjoint_insert_right, mem_insert, not_or]
    exact ⟨⟨⟨yr, rv⟩, wr, rv⟩, ⟨⟨⟨xy, xv⟩, yu, uv⟩, ⟨xw, xv⟩, wu, uv⟩⟩
  exact hy ((rig nr ((card_insert_of_notMem xu).trans nu) ((card_insert_of_notMem yv).trans nv)
    ((card_insert_of_notMem wv).trans nv) d (by rw [hx]; exact rb)).trans hw')

-- On distinct vertices of B, extensions on opposite sides cannot both be red.
private theorem not_both (rig : Rigid k c) {B U V : Finset (Fin N)} {x a b w : Fin N}
    (nb : B.card = k) (nu : U.card + 1 = k) (nv : V.card + 1 = k)
    (bu : Disjoint B U) (bv : Disjoint B V) (uv : Disjoint U V)
    (xb : x ∉ B) (xu : x ∉ U) (xv : x ∉ V) (ha : a ∈ B) (hb : b ∈ B) (ab : a ≠ b)
    (wb : w ∉ B) (wu : w ∉ U) (wv : w ∉ V) (xw : x ≠ w)
    (hw : c (insert w U) = c B) (hw' : c (insert w V) = c B)
    (ra : c (insert a U) ≠ c B) (rb : c (insert b V) ≠ c B) : False := by
  have hx := forced rig nb nu nv bu bv uv xb xu xv hb wb wu wv hw rb
  have au := disjoint_left.mp bu ha
  have av := disjoint_left.mp bv ha
  have bU := disjoint_left.mp bu hb
  have bV := disjoint_left.mp bv hb
  have bx : x ≠ b := fun e => xb (e ▸ hb)
  have aw : a ≠ w := fun e => wb (e ▸ ha)
  have d : Disjoint (insert a U ∪ insert x U) (insert b V ∪ insert w V) := by
    simp only [disjoint_union_left]
    simp only [disjoint_union_right]
    simp only [disjoint_insert_left]
    simp only [disjoint_insert_right, mem_insert, not_or]
    exact ⟨⟨⟨⟨ab, av⟩, bU, uv⟩, ⟨aw, av⟩, wu, uv⟩, ⟨⟨⟨bx, xv⟩, bU, uv⟩, ⟨xw, xv⟩, wu, uv⟩⟩
  exact rb ((rig ((card_insert_of_notMem au).trans nu) ((card_insert_of_notMem xu).trans nu)
    ((card_insert_of_notMem bV).trans nv) ((card_insert_of_notMem wv).trans nv) d
    (by rw [hx]; exact ra)).trans hw')

-- The other two sides of a blue square would be B and the entirely
-- exterior k-set F made from the leftovers and one vertex on each side.
private theorem no_blue (hk : 3 ≤ k) (avoid : Avoid k c) {B U V F : Finset (Fin N)}
    {a b : Fin N} (nb : B.card = k) (nu : U.card + 1 = k) (nv : V.card + 1 = k)
    (nf : F.card = k) (bu : Disjoint B U) (bv : Disjoint B V) (uv : Disjoint U V)
    (bf : Disjoint B F) (fu : One F U) (fv : One F V) (ha : a ∈ B) (hb : b ∈ B)
    (ab : a ≠ b) (cf : c F = c B) (ca : c (insert a U) = c B) : c (insert b V) ≠ c B := by
  intro cb
  have au := disjoint_left.mp bu ha
  have av := disjoint_left.mp bv ha
  have bU := disjoint_left.mp bu hb
  have bV := disjoint_left.mp bv hb
  have d : Disjoint (insert a U) (insert b V) := disjoint_insert_left.mpr
    ⟨by simp [ab, av], disjoint_insert_right.mpr ⟨bU, uv⟩⟩
  refine square hk avoid nb nf ((card_insert_of_notMem au).trans nu)
    ((card_insert_of_notMem bV).trans nv) bf d ?_ ?_ ?_ ?_ rfl cf ca cb
  · exact ⟨a, by rw [inter_insert_of_mem ha, disjoint_iff_inter_eq_empty.mp bu]; rfl⟩
  · exact ⟨b, by rw [inter_insert_of_mem hb, disjoint_iff_inter_eq_empty.mp bv]; rfl⟩
  · unfold One at *
    rwa [inter_insert_of_notMem (disjoint_left.mp bf ha)]
  · unfold One at *
    rwa [inter_insert_of_notMem (disjoint_left.mp bf hb)]

private theorem finish (hk : 3 ≤ k) (avoid : Avoid k c) (rig : Rigid k c)
    {R B U V F : Finset (Fin N)} {x y a b w : Fin N}
    (nr : R.card = k) (nb : B.card = k) (nu : U.card + 1 = k) (nv : V.card + 1 = k)
    (nf : F.card = k) (bu : Disjoint B U) (bv : Disjoint B V) (uv : Disjoint U V)
    (ru : Disjoint R U) (rv : Disjoint R V) (bf : Disjoint B F) (fu : One F U) (fv : One F V)
    (xr : x ∈ R) (xb : x ∉ B) (yb : y ∈ B) (yr : y ∉ R)
    (ha : a ∈ B) (hb : b ∈ B) (ay : a ≠ y) (by' : b ≠ y) (ab : a ≠ b)
    (wb : w ∉ B) (wr : w ∉ R) (wu : w ∉ U) (wv : w ∉ V)
    (hw : c (insert w U) = c B) (hw' : c (insert w V) = c B)
    (cf : c F = c B) (rb : c R ≠ c B) : False := by
  have xw : x ≠ w := fun e => wr (e ▸ xr)
  have xu := disjoint_left.mp ru xr
  have xv := disjoint_left.mp rv xr
  have yV := blue_end rig nr nb nu nv bu bv uv rv xb xu xv yb yr wb wr wu wv xw hw hw' rb
  have yU := blue_end rig nr nb nv nu bv bu uv.symm ru xb xv xu yb yr wb wr wv wu xw hw' hw rb
  have ra := no_blue hk avoid nb nv nu nf bv bu uv.symm bf fv fu yb ha ay.symm cf yV
  have rb' := no_blue hk avoid nb nu nv nf bu bv uv bf fu fv yb hb by'.symm cf yU
  exact not_both rig nb nu nv bu bv uv xb xu xv ha hb ab wb wu wv xw hw hw' ra rb'

private theorem oriented (hk : 3 ≤ k) (avoid : Avoid k c) (rig : Rigid k c)
    {E U V F : Finset (Fin N)} {x y w : Fin N}
    (ne : E.card + 1 = k) (ex : x ∉ E) (ey : y ∉ E) (xy : x ≠ y)
    (nu : U.card + 1 = k) (nv : V.card + 1 = k) (nf : F.card = k)
    (eu : Disjoint E U) (ev : Disjoint E V) (ef : Disjoint E F)
    (xu : x ∉ U) (xv : x ∉ V) (yu : y ∉ U) (yv : y ∉ V) (yf : y ∉ F)
    (uv : Disjoint U V) (fu : One F U) (fv : One F V)
    (we : w ∉ E) (wx : w ≠ x) (wy : w ≠ y) (wu : w ∉ U) (wv : w ∉ V)
    (hw : c (insert w U) = c F) (hw' : c (insert w V) = c F) (cf : c F = c (insert y E))
    (rb : c (insert x E) ≠ c (insert y E)) : False := by
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (show 1 < E.card by omega)
  exact finish hk avoid rig ((card_insert_of_notMem ex).trans ne) ((card_insert_of_notMem ey).trans ne)
    nu nv nf (disjoint_insert_left.mpr ⟨yu, eu⟩) (disjoint_insert_left.mpr ⟨yv, ev⟩) uv
    (disjoint_insert_left.mpr ⟨xu, eu⟩) (disjoint_insert_left.mpr ⟨xv, ev⟩)
    (disjoint_insert_left.mpr ⟨yf, ef⟩) fu fv (mem_insert_self _ _) (by simp [xy, ex])
    (mem_insert_self _ _) (by simp [xy.symm, ey]) (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    (fun e => ey (e ▸ ha)) (fun e => ey (e ▸ hb)) ab (by simp [wy, we]) (by simp [wx, we]) wu wv
    (hw.trans cf) (hw'.trans cf) cf rb

-- Partition the 3k−4 unused vertices into U,V of size k−1 each and
-- a remainder of size k−2. All k-sets in the complement have one color.
private theorem exterior (hk : 3 ≤ k) (hn : N = (k-1)*4+1) (avoid : Avoid k c)
    (P : Pair k c) : False := by
  have rig : Rigid k c := rigid hk hn avoid
  let W := P.supportᶜ
  have nw : W.card = 3*k-4 := by
    unfold W
    rw [card_compl, Fintype.card_fin, P.size]
    omega
  have dw : Disjoint P.support W := disjoint_left.mpr fun _ hs hw => mem_compl.mp hw hs
  have mono {A B : Finset (Fin N)} (ha : A ⊆ W) (hb : B ⊆ W)
      (na : A.card = k) (nb : B.card = k) : c A = c B := by
    have xs : insert P.x P.core ⊆ P.support := insert_subset (mem_insert_self _ _) P.core_sub
    have ys : insert P.y P.core ⊆ P.support := subset_insert _ _
    exact rig ((card_insert_of_notMem P.ex).trans P.n) ((card_insert_of_notMem P.ey).trans P.n)
      na nb (dw.mono (union_subset xs ys) (union_subset ha hb)) P.diff
  obtain ⟨U, hu, nU⟩ := take_set (show k-1 ≤ W.card by omega)
  obtain ⟨V, hV, nV⟩ := take_set (show k-1 ≤ (W \ U).card by rw [card_sdiff_of_subset hu]; omega)
  have hv := hV.trans sdiff_subset
  have uv : Disjoint U V := disjoint_sdiff.mono_right hV
  let T := W \ (U ∪ V)
  have ht : T ⊆ W := sdiff_subset
  have nt : T.card = k-2 := by
    unfold T
    rw [card_sdiff_of_subset (union_subset hu hv), card_union_of_disjoint uv]
    omega
  obtain ⟨ut, vt⟩ := disjoint_union_left.mp (show Disjoint (U ∪ V) T from disjoint_sdiff)
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨u, hu'⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨v, hv'⟩ := card_pos.mp (show 0 < V.card by omega)
  have wu := disjoint_right.mp ut hw
  have wv := disjoint_right.mp vt hw
  have un := disjoint_left.mp uv hu'
  have vn := disjoint_right.mp uv hv'
  have ut' := disjoint_left.mp ut hu'
  have vt' := disjoint_left.mp vt hv'
  have une : u ≠ v := fun eq => un (eq ▸ hv')
  let F := insert u (insert v T)
  have hf : F ⊆ W := insert_subset (hu hu') (insert_subset (hv hv') ht)
  have nf : F.card = k := by
    unfold F
    rw [card_insert_of_notMem (by simp [une, ut']), card_insert_of_notMem vt']
    omega
  have fu : One F U := by
    refine ⟨u, ?_⟩
    unfold F
    rw [insert_inter_of_mem hu', insert_inter_of_notMem vn, disjoint_iff_inter_eq_empty.mp ut.symm]
    rfl
  have fv : One F V := by
    refine ⟨v, ?_⟩
    unfold F
    rw [insert_inter_of_notMem un, insert_inter_of_mem hv', disjoint_iff_inter_eq_empty.mp vt.symm]
    rfl
  have nu : U.card+1 = k := by omega
  have nv : V.card+1 = k := by omega
  have colU := mono (insert_subset (ht hw) hu) hf ((card_insert_of_notMem wu).trans nu) nf
  have colV := mono (insert_subset (ht hw) hv) hf ((card_insert_of_notMem wv).trans nv) nf
  have xs : P.x ∈ P.support := mem_insert_self _ _
  have ys : P.y ∈ P.support := mem_insert_of_mem (mem_insert_self _ _)
  have xw := disjoint_left.mp dw xs
  have yw := disjoint_left.mp dw ys
  have ew := dw.mono_left P.core_sub
  have wx : w ≠ P.x := fun eq => xw (eq ▸ ht hw)
  have wy : w ≠ P.y := fun eq => yw (eq ▸ ht hw)
  have we := disjoint_right.mp ew (ht hw)
  by_cases h : c F = c (insert P.y P.core)
  · exact oriented hk avoid rig P.n P.ex P.ey P.xy nu nv nf (ew.mono_right hu) (ew.mono_right hv)
      (ew.mono_right hf) (fun t => xw (hu t)) (fun t => xw (hv t)) (fun t => yw (hu t))
      (fun t => yw (hv t)) (fun t => yw (hf t)) uv fu fv we wx wy wu wv colU colV h P.diff
  · have he := (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne P.diff).symm
    exact oriented hk avoid rig P.n P.ey P.ex P.xy.symm nu nv nf (ew.mono_right hu) (ew.mono_right hv)
      (ew.mono_right hf) (fun t => yw (hu t)) (fun t => yw (hv t)) (fun t => xw (hu t))
      (fun t => xw (hv t)) (fun t => xw (hf t)) uv fu fv we wy wx wu wv colU colV he P.diff.symm

end LooseSquare

open LooseSquare in
theorem OMA.solution : OMA.R_arxiv_1806_07720_R1_H2_R2.H1 := by
  intro k hk c
  by_contra h
  have avoid : Avoid k c := by
    rintro (_ | _) hc
    · exact h (Or.inr hc)
    · exact h (Or.inl hc)
  obtain ⟨P, _⟩ := Pair.extract (mixed_all hk rfl avoid)
  exact exterior hk rfl avoid P

