import OMAStatements.S_mo_297911
import Mathlib

namespace OMA.X_mo_297911
open OMA.S_mo_297911 OMA.S_mo_297911.CubeUpper OMA.S_mo_297911.CubeGeometry

lemma point_apply {d : ℕ} (v : Vertex d) (i : Fin d) :
    (point v) i = if v i then 1 else 0 := by
  simp [point]

lemma point_inj {d : ℕ} : Function.Injective (point (d := d)) := by
  intro v w h
  funext i
  have := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h
  simp only [point_apply] at this
  cases hv : v i <;> cases hw : w i <;> simp [hv, hw] at this ⊢

lemma face_none {d : ℕ} (v w : Vertex d) (i : Fin d) : face v w i = none ↔ v i ≠ w i := by
  unfold face; split_ifs with h <;> simp [h]

lemma dist_point {d : ℕ} (v w : Vertex d) :
    dist (point v) (point w) = Real.sqrt (dim (face v w)) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  unfold dim free
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [point_apply, point_apply, Real.dist_eq]
  cases hv : v i <;> cases hw : w i <;> simp [face, hv, hw]

lemma comb_apply {d : ℕ} (a b : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (c : Fin d) :
    (a • x + b • y) c = a * x c + b * y c := by
  simp

/-- At an interior point of the segment, the minimal face is read off from the coordinates. -/
lemma interior_face {d : ℕ} (A B : Vertex d) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (c : Fin d) :
    face A B c = (if (a • point A + b • point B) c = 0 then some false
      else if (a • point A + b • point B) c = 1 then some true else none) := by
  rw [comb_apply, point_apply, point_apply]
  cases hA : A c <;> cases hB : B c
  · simp [face, hA, hB]
  · have h1 : b ≠ 0 := hb.ne'
    have h2 : b ≠ 1 := by intro h; linarith
    simp [face, hA, hB, h1, h2]
  · have h1 : a ≠ 0 := ha.ne'
    have h2 : a ≠ 1 := by intro h; linarith
    simp [face, hA, hB, h1, h2]
  · simp [face, hA, hB, hab]

lemma mid_apply {d : ℕ} (A B : Vertex d) (c : Fin d) :
    ((1/2 : ℝ) • point A + (1/2 : ℝ) • point B) c =
      (match face A B c with
        | some true => 1
        | some false => 0
        | none => 1/2) := by
  rw [comb_apply, point_apply, point_apply]
  cases hA : A c <;> cases hB : B c <;> simp [face, hA, hB] <;> norm_num

lemma vertex_not_interior {d : ℕ} (v C D : Vertex d) (hCD : C ≠ D) (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) (h : point v = a • point C + b • point D) : False := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hCD
  have hf := interior_face C D a b ha hb hab c
  rw [← h, (face_none C D c).mpr hc, point_apply] at hf
  cases hv : v c <;> simp [hv] at hf

lemma mem_seg {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)} (h : z ∈ segment ℝ x y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • x + b • y = z := h

/-- A point of a segment between cube vertices is an endpoint or an interior point. -/
lemma seg_trichotomy {d : ℕ} {A B : Vertex d} {z : EuclideanSpace ℝ (Fin d)}
    (h : z ∈ segment ℝ (point A) (point B)) :
    z = point A ∨ z = point B ∨
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ z = a • point A + b • point B := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_seg h
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have : b = 1 := by linarith
    subst this
    right; left; simp
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    have : a = 1 := by linarith
    subst this
    left; simp
  exact Or.inr (Or.inr ⟨a, b, ha0, hb0, hab, rfl⟩)

theorem simple_iff {d m : ℕ} (p : Fin (m+1) → Vertex d) (hp : Function.Injective p) :
    Simple p ↔ Function.Injective (edgeFaces p) := by
  have hne : ∀ i : Fin m, p i.castSucc ≠ p i.succ := fun i h =>
    (Fin.castSucc_lt_succ (i := i)).ne (hp h)
  constructor
  · intro hs i j hij
    by_contra hne'
    set z : EuclideanSpace ℝ (Fin d) :=
      (1/2 : ℝ) • point (p i.castSucc) + (1/2 : ℝ) • point (p i.succ) with hz
    have hz1 : z ∈ segment ℝ (point (p i.castSucc)) (point (p i.succ)) :=
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hz2 : z ∈ segment ℝ (point (p j.castSucc)) (point (p j.succ)) := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext c
      rw [hz, mid_apply, mid_apply]
      have := congrFun hij c
      simp only [edgeFaces] at this
      rw [this]
    obtain ⟨k, -, -, hk⟩ := hs i j hne' z hz1 hz2
    exact vertex_not_interior (p k) _ _ (hne i) (1/2) (1/2) (by norm_num) (by norm_num)
      (by norm_num) (hk.symm.trans hz)
  · intro hinj i j hij z hz1 hz2
    have key : ∀ (k : Fin (m+1)), z = point (p k) →
        ∃ k' : Fin (m+1), (k' = j.castSucc ∨ k' = j.succ) ∧ point (p k) = point (p k') := by
      intro k hk
      rcases seg_trichotomy hz2 with h | h | ⟨a, b, ha, hb, hab, h⟩
      · exact ⟨_, Or.inl rfl, hk ▸ h⟩
      · exact ⟨_, Or.inr rfl, hk ▸ h⟩
      · exact (vertex_not_interior (p k) _ _ (hne j) a b ha hb hab (hk ▸ h)).elim
    have finish : ∀ k : Fin (m+1), (k = i.castSucc ∨ k = i.succ) → z = point (p k) →
        ∃ k : Fin (m+1), (k = i.castSucc ∨ k = i.succ) ∧ (k = j.castSucc ∨ k = j.succ) ∧
          z = point (p k) := by
      intro k hk hzk
      obtain ⟨k', hk', he⟩ := key k hzk
      have : k = k' := hp (point_inj he)
      subst this
      exact ⟨k, hk, hk', hzk⟩
    rcases seg_trichotomy hz1 with h | h | ⟨a, b, ha, hb, hab, h⟩
    · exact finish _ (Or.inl rfl) h
    · exact finish _ (Or.inr rfl) h
    · rcases seg_trichotomy hz2 with h' | h' | ⟨a', b', ha', hb', hab', h'⟩
      · exact (vertex_not_interior _ _ _ (hne i) a b ha hb hab (h' ▸ h)).elim
      · exact (vertex_not_interior _ _ _ (hne i) a b ha hb hab (h' ▸ h)).elim
      · exfalso
        apply hij
        apply hinj
        funext c
        simp only [edgeFaces]
        rw [interior_face _ _ a b ha hb hab c, interior_face _ _ a' b' ha' hb' hab' c, ← h, ← h']

open Finset in
lemma card_faces_le (d k : ℕ) :
    (univ.filter (fun f : Face d => dim f = k)).card ≤ d.choose k * 2^(d-k) := by
  classical
  let T : Finset (Σ _ : Finset (Fin d), Fin d → Bool) :=
    (powersetCard k (univ : Finset (Fin d))).sigma
      (fun S => Fintype.piFinset (fun i => if i ∈ S then ({false} : Finset Bool) else univ))
  have hT : T.card = d.choose k * 2^(d-k) := by
    rw [card_sigma]
    have : ∀ S ∈ powersetCard k (univ : Finset (Fin d)),
        (Fintype.piFinset (fun i => if i ∈ S then ({false} : Finset Bool) else univ)).card
          = 2^(d-k) := by
      intro S hS
      rw [mem_powersetCard] at hS
      rw [Fintype.card_piFinset]
      have h1 : ∀ i, (if i ∈ S then ({false} : Finset Bool) else univ).card =
          if i ∈ S then 1 else 2 := by
        intro i; split_ifs <;> simp
      simp only [h1]
      rw [prod_ite, prod_const_one, one_mul, prod_const]
      congr 1
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
      simp [hS.2]
    rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [← hT]
  refine card_le_card_of_injOn (fun f => ⟨free f, fun i => (f i).getD false⟩) ?_ ?_
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf
    simp only [T, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ,
      true_and, Fintype.mem_piFinset]
    refine ⟨hf, fun i => ?_⟩
    split_ifs with h
    · simp only [free, mem_filter, mem_univ, true_and] at h
      simp [h]
    · simp
  · intro f _ f' _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    funext i
    have hi : (i ∈ free f) ↔ (i ∈ free f') := by rw [h1]
    simp only [free, mem_filter, mem_univ, true_and] at hi
    have h3 := congrFun h2 i
    rcases hfi : f i with _ | b <;> rcases hfi' : f' i with _ | b'
    · rfl
    · rw [hfi, hfi'] at hi; simp at hi
    · rw [hfi, hfi'] at hi; simp at hi
    · rw [hfi, hfi'] at h3; simp at h3; rw [h3]

lemma extra_nonneg (t k : ℕ) : 0 ≤ extra t k := by
  unfold extra; split_ifs with h
  · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast h.le))
  · exact le_refl _

lemma sqrt_le_extra (t k : ℕ) : Real.sqrt k ≤ Real.sqrt t + extra t k := by
  unfold extra; split_ifs with h
  · linarith
  · rw [add_zero]; exact Real.sqrt_le_sqrt (by exact_mod_cast (not_lt.mp h))

lemma dim_le {d : ℕ} (f : Face d) : dim f ≤ d := by
  unfold dim free
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma length_eq {d m : ℕ} (p : Fin (m+1) → Vertex d) :
    euclideanLength p = ∑ i : Fin m, Real.sqrt (dim (edgeFaces p i)) := by
  unfold euclideanLength edgeFaces
  simp only [dist_point]

open Finset in
theorem budget_bound {d m : ℕ} (p : Fin (m+1) → Vertex d) (hp : Function.Injective p)
    (hs : Simple p) (t : ℕ) : euclideanLength p ≤ budget d t := by
  classical
  have hinj := (simple_iff p hp).mp hs
  have hm : m ≤ 2^d - 1 := by
    have := Fintype.card_le_of_injective p hp
    simp at this
    omega
  rw [length_eq]
  calc ∑ i : Fin m, Real.sqrt (dim (edgeFaces p i))
      ≤ ∑ i : Fin m, (Real.sqrt t + extra t (dim (edgeFaces p i))) :=
        sum_le_sum (fun i _ => sqrt_le_extra _ _)
    _ = m * Real.sqrt t + ∑ i : Fin m, extra t (dim (edgeFaces p i)) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((2^d-1 : ℕ) : ℝ) * Real.sqrt t +
          ∑ k ∈ range (d+1), ((d.choose k * 2^(d-k) : ℕ) : ℝ) * extra t k := by
        gcongr
        calc ∑ i : Fin m, extra t (dim (edgeFaces p i))
              = ∑ f ∈ univ.image (edgeFaces p), extra t (dim f) := by
                rw [sum_image (fun i _ j _ h => hinj h)]
            _ ≤ ∑ f : Face d, extra t (dim f) :=
                sum_le_sum_of_subset_of_nonneg (subset_univ _)
                  (fun f _ _ => extra_nonneg _ _)
            _ = ∑ k ∈ range (d+1), ∑ f ∈ univ.filter (fun f : Face d => dim f = k),
                  extra t (dim f) := by
                rw [sum_fiberwise_of_maps_to]
                intro f _
                simp only [mem_range]
                exact Nat.lt_succ_of_le (dim_le f)
            _ = ∑ k ∈ range (d+1), ((univ.filter (fun f : Face d => dim f = k)).card : ℝ) *
                  extra t k := by
                refine sum_congr rfl (fun k _ => ?_)
                rw [sum_congr rfl (fun f hf => by rw [(mem_filter.mp hf).2]), sum_const,
                  nsmul_eq_mul]
            _ ≤ _ := by
                refine sum_le_sum (fun k _ => ?_)
                gcongr
                · exact extra_nonneg _ _
                · exact_mod_cast card_faces_le d k
    _ = budget d t := rfl

/-- The cube vertex whose coordinates are the low binary digits of `c`. -/
def vtx (d c : ℕ) : Vertex d := fun i => c.testBit i

/-- Number of the low `d` binary digits where `a` and `b` differ. -/
def wt (d a b : ℕ) : ℕ := (Finset.univ.filter (fun i : Fin d => (a ^^^ b).testBit i)).card

lemma dim_face_vtx (d a b : ℕ) : dim (face (vtx d a) (vtx d b)) = wt d a b := by
  unfold dim free wt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, face_none, vtx, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp

lemma testBit_high {d a i : ℕ} (ha : a < 2^d) (hi : d ≤ i) : a.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hi))

lemma vtx_inj {d a b : ℕ} (ha : a < 2^d) (hb : b < 2^d) (h : vtx d a = vtx d b) : a = b := by
  apply Nat.eq_iff_testBit_eq.mpr
  intro i
  by_cases hi : i < d
  · exact congrFun h ⟨i, hi⟩
  · rw [testBit_high ha (not_lt.mp hi), testBit_high hb (not_lt.mp hi)]

lemma face_vtx_inj {d a b a' b' : ℕ} (ha : a < 2^d) (hb : b < 2^d) (ha' : a' < 2^d)
    (hb' : b' < 2^d) (h : face (vtx d a) (vtx d b) = face (vtx d a') (vtx d b')) :
    (a ^^^ b, a &&& b) = (a' ^^^ b', a' &&& b') := by
  have key : ∀ i, (a ^^^ b).testBit i = (a' ^^^ b').testBit i ∧
      (a &&& b).testBit i = (a' &&& b').testBit i := by
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    by_cases hi : i < d
    · have := congrFun h ⟨i, hi⟩
      simp only [face, vtx] at this
      cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> cases h3 : a'.testBit i <;>
        cases h4 : b'.testBit i <;> simp [h1, h2, h3, h4] at this ⊢
    · have hi' := not_lt.mp hi
      simp [testBit_high ha hi', testBit_high hb hi', testBit_high ha' hi', testBit_high hb' hi']
  rw [Prod.mk.injEq]
  exact ⟨Nat.eq_iff_testBit_eq.mpr (fun i => (key i).1),
    Nat.eq_iff_testBit_eq.mpr (fun i => (key i).2)⟩

/-- The path through the vertices coded by the list. -/
def pth (d : ℕ) (Ls : List ℕ) (m : ℕ) : Fin (m+1) → Vertex d := fun i => vtx d (Ls.getD i 0)

lemma pth_inj {d m : ℕ} {Ls : List ℕ} (hlen : Ls.length = m + 1) (hlt : ∀ c ∈ Ls, c < 2^d)
    (hnd : Ls.Nodup) : Function.Injective (pth d Ls m) := by
  intro i j h
  have hi : (i : ℕ) < Ls.length := by rw [hlen]; exact i.2
  have hj : (j : ℕ) < Ls.length := by rw [hlen]; exact j.2
  simp only [pth, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  have := vtx_inj (hlt _ (List.getElem_mem hi)) (hlt _ (List.getElem_mem hj)) h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp this)

lemma pth_faces_inj {d m : ℕ} {Ls : List ℕ} (hlen : Ls.length = m + 1)
    (hlt : ∀ c ∈ Ls, c < 2^d)
    (hF : (List.zipWith (fun a b => (a ^^^ b, a &&& b)) Ls Ls.tail).Nodup) :
    Function.Injective (edgeFaces (pth d Ls m)) := by
  intro i j h
  have hi : (i : ℕ) + 1 < Ls.length := by omega
  have hj : (j : ℕ) + 1 < Ls.length := by omega
  simp only [edgeFaces, pth, Fin.coe_castSucc, Fin.val_succ,
    List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
    List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hi),
    List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hj)] at h
  have e := face_vtx_inj (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _))
    (hlt _ (List.getElem_mem _)) (hlt _ (List.getElem_mem _)) h
  have hzl : (List.zipWith (fun a b => (a ^^^ b, a &&& b)) Ls Ls.tail).length = m := by
    simp [hlen]
  have hi' : (i : ℕ) < (List.zipWith (fun a b => (a ^^^ b, a &&& b)) Ls Ls.tail).length := by
    rw [hzl]; exact i.2
  have hj' : (j : ℕ) < (List.zipWith (fun a b => (a ^^^ b, a &&& b)) Ls Ls.tail).length := by
    rw [hzl]; exact j.2
  apply Fin.ext
  apply (List.Nodup.getElem_inj_iff hF (i := i) (j := j) (hi := hi') (hj := hj')).mp
  simp only [List.getElem_zipWith, List.getElem_tail]
  exact e

lemma sum_fiber {m : ℕ} (W : Fin m → ℕ) (K : Finset ℕ) (hK : ∀ i, W i ∈ K) :
    ∑ i, Real.sqrt (W i) =
      ∑ k ∈ K, ((Finset.univ.filter (fun i => W i = k)).card : ℝ) * Real.sqrt k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := K) (fun i _ => hK i)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const,
    nsmul_eq_mul]

theorem attained_of (d t : ℕ) (Ls : List ℕ) (Lval : ℝ)
    (hlen : Ls.length = 2^d - 1 + 1) (hd : 2^d - 1 + 1 = 2^d) (hlt : ∀ c ∈ Ls, c < 2^d)
    (hnd : Ls.Nodup)
    (hF : (List.zipWith (fun a b => (a ^^^ b, a &&& b)) Ls Ls.tail).Nodup)
    (hsum : ∑ i : Fin (2^d-1), Real.sqrt (wt d (Ls.getD i 0) (Ls.getD (i+1) 0)) = Lval)
    (hb : budget d t = Lval) : attained d Lval := by
  have hinj := pth_inj (d := d) hlen hlt hnd
  have hfi := pth_faces_inj (d := d) hlen hlt hF
  refine ⟨2^d - 1, pth d Ls _, hd, hinj, (simple_iff _ hinj).mpr hfi, ?_, ?_⟩
  · rw [length_eq, ← hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [edgeFaces, pth, Fin.coe_castSucc, Fin.val_succ, dim_face_vtx]
  · intro j q hq hs
    rw [← hb]
    exact budget_bound q hq hs t

/-- Linear distinctness test with a bitmask of the values seen so far. -/
def distinctB : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, m => (!m.testBit a) && distinctB l (m ||| 2^a)

lemma distinctB_nodup : ∀ (l : List ℕ) (m : ℕ), distinctB l m = true →
    l.Nodup ∧ ∀ a ∈ l, m.testBit a = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | a :: l, m, h => by
    simp only [distinctB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := distinctB_nodup l _ h2
    refine ⟨List.nodup_cons.mpr ⟨fun ha => ?_, ih1⟩, ?_⟩
    · have := ih2 a ha
      simp [Nat.testBit_or, Nat.testBit_two_pow_self] at this
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h1
      · have := ih2 b hb
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

lemma nodup_of_B {l : List ℕ} (h : distinctB l 0 = true) : l.Nodup := (distinctB_nodup l 0 h).1

lemma nodupF_of_B {d : ℕ} {l : List ℕ}
    (h : distinctB ((List.zipWith (fun a b => (a ^^^ b, a &&& b)) l l.tail).map
      (fun pr => pr.1 * 2^d + pr.2)) 0 = true) :
    (List.zipWith (fun a b => (a ^^^ b, a &&& b)) l l.tail).Nodup :=
  List.Nodup.of_map _ (nodup_of_B h)

abbrev GF (d : ℕ) := GaloisField 2 d

lemma exists_gen (d : ℕ) (hd : d ≠ 0) : ∃ α : GF d, α ≠ 0 ∧ orderOf α = 2^d - 1 ∧
    ∀ x : GF d, x ≠ 0 → ∃ i < 2^d - 1, α^i = x := by
  classical
  let _ : Fintype (GF d) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GF d)ˣ)
  have hcard : Fintype.card (GF d) = 2^d := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 d hd]
  have hord : orderOf g = 2^d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  refine ⟨g, g.ne_zero, ?_, ?_⟩
  · rw [orderOf_units, hord]
  · intro x hx
    have := hg (Units.mk0 x hx)
    rw [mem_zpowers_iff_mem_range_orderOf] at this
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp this
    refine ⟨i, by rw [← hord]; exact Finset.mem_range.mp hi, ?_⟩
    have := congrArg Units.val he
    simpa using this

lemma exists_equiv (d : ℕ) (hd : 2 ≤ d) (u w : GF d) (hu : u ≠ 0) (hw : w ≠ 0) (huw : u ≠ w) :
    ∃ φ : GF d ≃ₗ[ZMod 2] (Fin d → ZMod 2),
      φ u = Pi.single ⟨0, by omega⟩ 1 ∧ φ w = Pi.single ⟨1, by omega⟩ 1 := by
  classical
  have hli : LinearIndepOn (ZMod 2) id ({u, w} : Set (GF d)) := by
    apply linearIndepOn_id_pair hu
    intro a
    fin_cases a
    · show ¬ (0 : ZMod 2) • u = w
      rw [zero_smul]; exact fun h => hw h.symm
    · show ¬ (1 : ZMod 2) • u = w
      rw [one_smul]; exact huw
  let b := Module.Basis.extend hli
  let ι := ↥(hli.extend (Set.subset_univ _))
  have hsub := hli.subset_extend (Set.subset_univ _)
  let iu : ι := ⟨u, hsub (by simp)⟩
  let iw : ι := ⟨w, hsub (by simp)⟩
  have hne : iu ≠ iw := fun h => huw (congrArg Subtype.val h)
  let _ : Fintype ι := Fintype.ofFinite _
  have hcard : Fintype.card ι = d := by
    rw [← Module.finrank_eq_card_basis b, GaloisField.finrank 2 (by omega)]
  let e0 : ι ≃ Fin d := Fintype.equivFinOfCardEq hcard
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  let e1 : ι ≃ Fin d := e0.trans (Equiv.swap (e0 iu) z)
  have h1u : e1 iu = z := by simp [e1]
  let e2 : ι ≃ Fin d := e1.trans (Equiv.swap (e1 iw) o)
  have h2u : e2 iu = z := by
    simp only [e2, Equiv.trans_apply, h1u]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro h; rw [← h1u] at h; exact hne (e1.injective h)
    · exact hzo
  have h2w : e2 iw = o := by simp [e2]
  let b' := b.reindex e2
  refine ⟨b'.equivFun, ?_, ?_⟩
  · have : b' (e2 iu) = u := by
      simp [b', Module.Basis.reindex_apply, b, iu]
    rw [h2u] at this
    rw [← this]
    funext j
    rw [Module.Basis.equivFun_self]
    show _ = (Pi.single z (1 : ZMod 2) : Fin d → ZMod 2) j
    rw [Pi.single_apply]
    by_cases h : z = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · have : b' (e2 iw) = w := by
      simp [b', Module.Basis.reindex_apply, b, iw]
    rw [h2w] at this
    rw [← this]
    funext j
    rw [Module.Basis.equivFun_self]
    show _ = (Pi.single o (1 : ZMod 2) : Fin d → ZMod 2) j
    rw [Pi.single_apply]
    by_cases h : o = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

open Finset

def toV {d : ℕ} (x : Fin d → ZMod 2) : Vertex d := fun i => decide (x i = 1)

lemma zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma toV_eq_iff {d : ℕ} (x y : Fin d → ZMod 2) (i : Fin d) :
    toV x i = toV y i ↔ x i = y i := by
  simp only [toV]
  rcases zmod2 (x i) with h | h <;> rcases zmod2 (y i) with h' | h' <;> simp [h, h']

lemma toV_inj {d : ℕ} : Function.Injective (toV (d := d)) := fun x y h =>
  funext fun i => (toV_eq_iff x y i).mp (congrFun h i)

def supp {d : ℕ} (x : Fin d → ZMod 2) : Finset (Fin d) := univ.filter (fun i => x i ≠ 0)

lemma free_face_toV {d : ℕ} (x y : Fin d → ZMod 2) :
    free (face (toV x) (toV y)) = supp (y - x) := by
  ext i
  simp only [free, supp, mem_filter, mem_univ, true_and, face_none, Pi.sub_apply, ne_eq,
    sub_eq_zero]
  rw [toV_eq_iff]
  exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

lemma eq_of_supp {d : ℕ} {x y : Fin d → ZMod 2} (h : supp x = supp y) : x = y := by
  funext i
  have := congrArg (fun s => i ∈ s) h
  simp only [supp, mem_filter, mem_univ, true_and, eq_iff_iff] at this
  rcases zmod2 (x i) with hx | hx <;> rcases zmod2 (y i) with hy | hy <;> simp_all

lemma supp_single {d : ℕ} (z : Fin d) : supp (Pi.single z (1 : ZMod 2)) = {z} := by
  ext i
  simp only [supp, mem_filter, mem_univ, true_and, mem_singleton]
  by_cases h : i = z
  · subst h; simp
  · simp [Pi.single_apply, h]

lemma card_supp (d k : ℕ) (hk : 0 < k) :
    (univ.filter (fun x : Fin d → ZMod 2 => x ≠ 0 ∧ (supp x).card = k)).card = d.choose k := by
  classical
  rw [show d.choose k = (powersetCard k (univ : Finset (Fin d))).card by simp]
  apply Finset.card_nbij' supp (fun S i => if i ∈ S then 1 else 0)
  · intro x hx
    simp only [mem_coe, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and]
    exact hx.2
  · intro S hS
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and] at hS
    have hsupp : supp (fun i => if i ∈ S then (1 : ZMod 2) else 0) = S := by
      ext i; by_cases h : i ∈ S <;> simp [supp, h]
    simp only [mem_coe, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, hsupp, hS,
      and_true]
    intro h0
    have : S = ∅ := by rw [← hsupp, h0]; ext i; simp [supp]
    rw [this] at hS; simp at hS; omega
  · intro x _
    funext i
    by_cases h : i ∈ supp x
    · simp only [h, if_true]
      simp only [supp, mem_filter, mem_univ, true_and] at h
      rcases zmod2 (x i) with hx | hx
      · exact absurd hx h
      · exact hx.symm
    · simp only [h, if_false]
      simp only [supp, mem_filter, mem_univ, true_and, not_not] at h
      exact h.symm
  · intro S _
    ext i; by_cases h : i ∈ S <;> simp [supp, h]

lemma vec_cases {d : ℕ} (z : Fin d) (x : Fin d → ZMod 2) (h : ∀ c, c ≠ z → x c = 0) :
    x = 0 ∨ x = Pi.single z 1 := by
  rcases zmod2 (x z) with hz | hz
  · left; funext c
    by_cases hc : c = z
    · subst hc; exact hz
    · exact h c hc
  · right; funext c
    by_cases hc : c = z
    · subst hc; simp [hz]
    · simp [hc, h c hc]

lemma two_eq_zero_GF (d : ℕ) : (2 : GF d) = 0 := by
  have := CharP.cast_eq_zero (GF d) 2
  simpa using this

lemma count_shift (M : ℕ) (P : ℕ → Prop) [DecidablePred P] (b : Prop) [Decidable b]
    (hb : b ↔ P M) :
    (if b then 1 else 0) + (univ.filter (fun j : Fin M => P j)).card =
      (univ.filter (fun j : Fin (M+1) => P j)).card := by
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last]
  rw [add_comm]
  congr 1
  simp only [hb]

theorem part4_ge2 (d : ℕ) (hd : 2 ≤ d) :
    ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧ Simple p ∧
      (∀ k : ℕ, 0 < k → (univ.filter (fun i => dim (edgeFaces p i) = k)).card = d.choose k) ∧
      euclideanLength p = ∑ k ∈ range (d+1), (d.choose k : ℝ) * Real.sqrt k := by
  classical
  obtain ⟨α, hα0, hord, hsurj⟩ := exists_gen d (by omega)
  have hN : 4 ≤ 2^d := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^d := Nat.pow_le_pow_right (by norm_num) hd
  have hα1 : α ≠ 1 := by intro h; rw [h, orderOf_one] at hord; omega
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  set β : GF d := (α - 1)⁻¹ with hβ
  have hβα : β * (α - 1) = 1 := inv_mul_cancel₀ hαm1
  have hβ0 : β ≠ 0 := inv_ne_zero hαm1
  have hw0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have huw : β ≠ α⁻¹ := by
    intro h
    have h2 : α - 1 = α := inv_injective h
    have : (1 : GF d) = 0 := by linear_combination -h2
    exact one_ne_zero this
  have hβ1 : β ≠ 1 := by
    intro h
    rw [h, one_mul] at hβα
    have : α = 0 := by linear_combination hβα + two_eq_zero_GF d
    exact hα0 this
  obtain ⟨φ, hφu, hφw⟩ := exists_equiv d hd β α⁻¹ hβ0 hw0 huw
  set z : Fin d := ⟨0, by omega⟩ with hz
  -- the sequence in the field
  let s : ℕ → GF d := fun i => if i = 0 then 0 else β * α^(i-1)
  let D : ℕ → GF d := fun i => if i = 0 then β else α^(i-1)
  have hsD : ∀ i, s (i+1) - s i = D i := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [s, D]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [s, D, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        Nat.add_sub_cancel]
      rw [pow_succ]
      linear_combination (α^j) * hβα
  have hpow_inj : ∀ i j : ℕ, i < 2^d - 1 → j < 2^d - 1 → α^i = α^j → i = j := by
    intro i j hi hj h
    exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hord]; exact hi)
      (by rw [Set.mem_Iio, hord]; exact hj) h
  have hs_inj : ∀ i j : ℕ, i < 2^d → j < 2^d → s i = s j → i = j := by
    intro i j hi hj h
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · exfalso; simp only [s, if_pos rfl, (Nat.pos_iff_ne_zero.mp hj0), if_false] at h
      exact mul_ne_zero hβ0 (pow_ne_zero _ hα0) h.symm
    · exfalso; simp only [s, if_pos rfl, (Nat.pos_iff_ne_zero.mp hi0), if_false] at h
      exact mul_ne_zero hβ0 (pow_ne_zero _ hα0) h
    · simp only [s, (Nat.pos_iff_ne_zero.mp hi0), (Nat.pos_iff_ne_zero.mp hj0), if_false] at h
      have := hpow_inj _ _ (by omega) (by omega) (mul_left_cancel₀ hβ0 h)
      omega
  let p : Fin ((2^d-1)+1) → Vertex d := fun i => toV (φ (s i))
  have hp_inj : Function.Injective p := by
    intro i j h
    have h1 := φ.injective (toV_inj h)
    exact Fin.ext (hs_inj _ _ (by omega) (by omega) h1)
  have hfree : ∀ i : Fin (2^d-1), free (edgeFaces p i) = supp (φ (D i)) := by
    intro i
    simp only [edgeFaces, p, free_face_toV, Fin.coe_castSucc, Fin.val_succ, ← map_sub, hsD]
  have hdim : ∀ i : Fin (2^d-1), dim (edgeFaces p i) = (supp (φ (D i))).card := by
    intro i; unfold dim; rw [hfree]
  have hD_inj : ∀ i j : Fin (2^d-1), D i = D j → (i : ℕ) ≠ 0 → (j : ℕ) ≠ 0 → i = j := by
    intro i j h hi hj
    simp only [D, hi, hj, if_false] at h
    have := hpow_inj _ _ (by omega) (by omega) h
    exact Fin.ext (by omega)
  -- the two edges with the repeated difference have different faces
  have hrep : ∀ i j : Fin (2^d-1), (i : ℕ) = 0 → (j : ℕ) ≠ 0 →
      edgeFaces p i ≠ edgeFaces p j := by
    intro i j hi hj h
    have hDij : D i = D j := by
      apply φ.injective; apply eq_of_supp; rw [← hfree, ← hfree, h]
    have hDj : α^((j : ℕ) - 1) = β := by
      have := hDij; simp only [D, hi, hj, if_true, if_false] at this; exact this.symm
    have hsj : s j = β * β := by
      simp only [s, hj, if_false, hDj]
    have hsupp : supp (φ (D i)) = {z} := by
      simp only [D, hi, if_true, hφu]; exact supp_single z
    -- coordinates outside z of the start of edge j vanish
    have hcoord : ∀ c, c ≠ z → φ (β * β) c = 0 := by
      intro c hc
      have hfc := congrFun h c
      have hci : c ∉ free (edgeFaces p i) := by rw [hfree, hsupp]; simpa using hc
      have hcj : c ∉ free (edgeFaces p j) := by rw [← h]; exact hci
      simp only [free, mem_filter, mem_univ, true_and, not_not] at hci hcj
      simp only [edgeFaces, face, p, Fin.coe_castSucc, Fin.val_succ] at hfc hci hcj
      have hs0 : s (i : ℕ) = 0 := by simp [s, hi]
      rw [hs0, hsj] at hfc
      split_ifs at hfc with h1 h2 h2
      all_goals first
        | (simp only [Option.some.injEq] at hfc
           have e := (toV_eq_iff _ _ c).mp hfc
           simpa using e.symm)
        | (rw [hs0] at hci; exact absurd hci h1)
        | (rw [hs0, if_neg h1] at hci; exact absurd rfl hci)
        | simp at hfc
    rcases vec_cases z (φ (β * β)) hcoord with h0 | h1
    · have : β * β = 0 := by rw [← map_zero φ] at h0; exact φ.injective h0
      exact hβ0 (mul_self_eq_zero.mp this)
    · rw [← hφu] at h1
      have : β * β = β := φ.injective h1
      exact hβ1 (by
        have := mul_left_cancel₀ hβ0 (this.trans (mul_one β).symm)
        exact this)
  have hface_inj : Function.Injective (edgeFaces p) := by
    intro i j h
    by_contra hij
    have hDij : D i = D j := by
      apply φ.injective; apply eq_of_supp; rw [← hfree, ← hfree, h]
    by_cases hi : (i : ℕ) = 0
    · have hj : (j : ℕ) ≠ 0 := fun hj => hij (Fin.ext (hi.trans hj.symm))
      exact hrep i j hi hj h
    · by_cases hj : (j : ℕ) = 0
      · exact hrep j i hj hi h.symm
      · exact hij (hD_inj i j hDij hi hj)
  have hαM : α^(2^d - 2) = α⁻¹ := by
    have h1 : α^(2^d - 2) * α = 1 := by
      rw [← pow_succ, show 2^d - 2 + 1 = orderOf α by omega, pow_orderOf_eq_one]
    exact eq_inv_of_mul_eq_one_left h1
  have hcount : ∀ k : ℕ, 0 < k →
      (univ.filter (fun i : Fin (2^d-1) => dim (edgeFaces p i) = k)).card = d.choose k := by
    intro k hk
    let _ : Fintype (GF d) := Fintype.ofFinite _
    set M := 2^d - 2 with hMdef
    have hM : 2^d - 1 = M + 1 := by omega
    have hA : (univ.filter (fun i : Fin (2^d-1) => dim (edgeFaces p i) = k)).card =
        (univ.filter (fun j : Fin (M+1) => (supp (φ (D j))).card = k)).card := by
      apply Finset.card_equiv (finCongr hM)
      intro i
      simp [hdim]
    have hB := Fin.card_filter_univ_succ' (fun j : Fin (M+1) => (supp (φ (D j))).card = k)
    have hD0 : D ((0 : Fin (M+1)) : ℕ) = β := by simp [D]
    have hDs : ∀ j : Fin M, D ((Fin.succ j : Fin (M+1)) : ℕ) = α^(j : ℕ) := by
      intro j; simp [D]
    simp only [hD0, hDs] at hB
    have hQ : ((supp (φ β)).card = k) ↔ ((supp (φ (α^M))).card = k) := by
      rw [hαM, hφu, hφw, supp_single, supp_single]
      simp
    have hC := count_shift M (fun j => (supp (φ (α^j))).card = k) _ hQ
    have hD : (univ.filter (fun j : Fin (M+1) => (supp (φ (α^(j : ℕ)))).card = k)).card =
        (univ.filter (fun x : GF d => x ≠ 0 ∧ (supp (φ x)).card = k)).card := by
      apply Finset.card_bij (fun (j : Fin (M+1)) _ => α^(j : ℕ))
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact ⟨pow_ne_zero _ hα0, hj⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (hpow_inj _ _ (by omega) (by omega) h)
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        obtain ⟨i, hi, hix⟩ := hsurj x hx.1
        refine ⟨⟨i, by omega⟩, ?_, hix⟩
        simp only [mem_filter, mem_univ, true_and]
        rw [hix]; exact hx.2
    have hE : (univ.filter (fun x : GF d => x ≠ 0 ∧ (supp (φ x)).card = k)).card =
        (univ.filter (fun y : Fin d → ZMod 2 => y ≠ 0 ∧ (supp y).card = k)).card := by
      apply Finset.card_equiv φ.toEquiv
      intro x
      simp only [mem_filter, mem_univ, true_and, LinearEquiv.coe_toEquiv, ne_eq,
        LinearEquiv.map_eq_zero_iff]
    rw [hA, hB, hC, hD, hE, card_supp d k hk]
  refine ⟨p, hp_inj, (simple_iff p hp_inj).mpr hface_inj, hcount, ?_⟩
  rw [length_eq, sum_fiber _ (range (d+1)) (fun i => mem_range.mpr (Nat.lt_succ_of_le (dim_le _)))]
  refine sum_congr rfl (fun k _ => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [hcount k hk]

lemma fin_eq_of {n : ℕ} (h : n = 1) (a b : Fin n) : a = b :=
  Fin.ext (by have := a.2; have := b.2; omega)

theorem part4 (d : ℕ) :
    ∃ p : Fin ((2^d-1)+1) → Vertex d, Function.Injective p ∧ Simple p ∧
      (∀ k : ℕ, 0 < k → (univ.filter (fun i => dim (edgeFaces p i) = k)).card = d.choose k) ∧
      euclideanLength p = ∑ k ∈ range (d+1), (d.choose k : ℝ) * Real.sqrt k := by
  rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd
  · refine ⟨fun _ => fun i => i.elim0, fun a b _ => fin_eq_of (by norm_num) a b, ?_, ?_, ?_⟩
    · rw [simple_iff _ (fun a b _ => fin_eq_of (by norm_num) a b)]
      intro i; exact i.elim0
    · intro k hk
      rw [Nat.choose_eq_zero_of_lt hk]
      simp
    · rw [length_eq]; simp
  · let p : Fin ((2^1-1)+1) → Vertex 1 := fun i => fun _ => decide ((i : ℕ) = 1)
    have hp : Function.Injective p := by
      intro a b h
      have := congrFun h 0
      simp only [p, decide_eq_decide] at this
      apply Fin.ext
      have ha := a.2; have hb := b.2
      simp at ha hb
      omega
    have hdim : ∀ i : Fin (2^1-1), dim (edgeFaces p i) = 1 := by
      intro i
      have hi : i = ⟨0, by norm_num⟩ := fin_eq_of (by norm_num) _ _
      subst hi
      decide
    refine ⟨p, hp, ?_, ?_, ?_⟩
    · rw [simple_iff _ hp]
      intro a b _
      exact fin_eq_of (by norm_num) a b
    · intro k hk
      by_cases h1 : k = 1
      · subst h1
        simp only [hdim]
        simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k)]
        simp only [hdim]
        simp [Ne.symm h1]
    · rw [length_eq]
      simp only [hdim]
      simp [Finset.sum_range_succ]
  · exact part4_ge2 d hd


section DP
variable {V F : Type*} [DecidableEq V] [DecidableEq F] (fc : V → V → F) (ds : V → V → ℝ)

def Legal (n : ℕ) (x : V) (U : Finset V) (S : Finset F) (v : List V) : Prop :=
  v.length = n ∧ v.Nodup ∧ (∀ y ∈ v, y ∈ U) ∧ (CubeDP.faces fc x v).Nodup ∧
    ∀ f ∈ CubeDP.faces fc x v, f ∉ S

lemma legal_cons (n : ℕ) (x y : V) (U : Finset V) (S : Finset F) (v : List V) :
    Legal fc (n+1) x U S (y :: v) ↔
      y ∈ U ∧ fc x y ∉ S ∧ Legal fc n y (U.erase y) (insert (fc x y) S) v := by
  simp only [Legal, CubeDP.faces, List.length_cons, add_left_inj, List.nodup_cons,
    List.mem_cons, forall_eq_or_imp, Finset.mem_erase, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩
    exact ⟨h4, h8, h1, h3, fun z hz => ⟨fun e => h2 (e ▸ hz), h5 z hz⟩, h7,
      fun f hf => ⟨fun e => h6 (e ▸ hf), h9 f hf⟩⟩
  · rintro ⟨h4, h8, h1, h3, h5, h7, h9⟩
    exact ⟨h1, ⟨fun hy => (h5 y hy).1 rfl, h3⟩, ⟨h4, fun z hz => (h5 z hz).2⟩,
      ⟨fun hf => (h9 _ hf).1 rfl, h7⟩, h8, fun f hf => (h9 f hf).2⟩

theorem best_spec : ∀ (n : ℕ) (x : V) (U : Finset V) (S : Finset F),
    (∀ w, CubeDP.best fc ds n x U S = some w → Legal fc n x U S w ∧
      ∀ v, Legal fc n x U S v → CubeDP.weight ds x v ≤ CubeDP.weight ds x w) ∧
    (CubeDP.best fc ds n x U S = none ↔ ¬ ∃ v, Legal fc n x U S v)
  | 0, x, U, S => by
    have hnil : Legal fc 0 x U S [] := by simp [Legal, CubeDP.faces]
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [CubeDP.best, Option.some.injEq] at hw
      subst hw
      refine ⟨hnil, fun v hv => ?_⟩
      rw [List.length_eq_zero_iff.mp hv.1]
    · simp only [CubeDP.best, reduceCtorEq, false_iff, not_not]
      exact ⟨[], hnil⟩
  | n+1, x, U, S => by
    classical
    set g : V → Option (List V) := fun y => if fc x y ∈ S then none else
      (CubeDP.best fc ds n y (U.erase y) (insert (fc x y) S)).map (y :: ·) with hg
    have hb : CubeDP.best fc ds (n+1) x U S =
        (U.toList.filterMap g).argmax (CubeDP.weight ds x) := rfl
    -- every candidate is legal
    have cand_legal : ∀ w ∈ U.toList.filterMap g, Legal fc (n+1) x U S w ∧
        ∀ v, Legal fc (n+1) x U S v → (∃ w' ∈ U.toList.filterMap g,
          CubeDP.weight ds x v ≤ CubeDP.weight ds x w') := by
      intro w hw
      obtain ⟨y, hyU, hy⟩ := List.mem_filterMap.mp hw
      simp only [hg] at hy
      split_ifs at hy with hS
      obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hy
      have ih := (best_spec n y (U.erase y) (insert (fc x y) S)).1 w' hw'
      refine ⟨(legal_cons fc n x y U S w').mpr ⟨Finset.mem_toList.mp hyU, hS, ih.1⟩, ?_⟩
      intro v hv
      obtain ⟨y', v', rfl⟩ : ∃ y' v', v = y' :: v' := by
        rcases v with _ | ⟨y', v'⟩
        · simp [Legal] at hv
        · exact ⟨y', v', rfl⟩
      obtain ⟨hy'U, hy'S, hv'⟩ := (legal_cons fc n x y' U S v').mp hv
      have ih' := best_spec n y' (U.erase y') (insert (fc x y') S)
      obtain ⟨w'', hw''⟩ : ∃ w'', CubeDP.best fc ds n y' (U.erase y') (insert (fc x y') S)
          = some w'' := by
        rcases h : CubeDP.best fc ds n y' (U.erase y') (insert (fc x y') S) with _ | w''
        · exact ((ih'.2.mp h) ⟨v', hv'⟩).elim
        · exact ⟨w'', rfl⟩
      refine ⟨y' :: w'', List.mem_filterMap.mpr ⟨y', Finset.mem_toList.mpr hy'U, ?_⟩, ?_⟩
      · simp only [hg, if_neg hy'S, hw'', Option.map_some]
      · simp only [CubeDP.weight]
        linarith [(ih'.1 w'' hw'').2 v' hv']
    refine ⟨fun w hw => ?_, ?_⟩
    · rw [hb] at hw
      have hwm := List.argmax_mem hw
      refine ⟨(cand_legal w hwm).1, fun v hv => ?_⟩
      obtain ⟨w', hw'm, hle⟩ := (cand_legal w hwm).2 v hv
      exact hle.trans (List.le_of_mem_argmax hw'm hw)
    · rw [hb, List.argmax_eq_none]
      constructor
      · intro h ⟨v, hv⟩
        -- a legal v gives a candidate
        obtain ⟨y', v', rfl⟩ : ∃ y' v', v = y' :: v' := by
          rcases v with _ | ⟨y', v'⟩
          · simp [Legal] at hv
          · exact ⟨y', v', rfl⟩
        obtain ⟨hy'U, hy'S, hv'⟩ := (legal_cons fc n x y' U S v').mp hv
        have ih' := best_spec n y' (U.erase y') (insert (fc x y') S)
        rcases hh : CubeDP.best fc ds n y' (U.erase y') (insert (fc x y') S) with _ | w''
        · exact (ih'.2.mp hh) ⟨v', hv'⟩
        · have : (y' :: w'') ∈ U.toList.filterMap g :=
            List.mem_filterMap.mpr ⟨y', Finset.mem_toList.mpr hy'U, by
              simp only [hg, if_neg hy'S, hh, Option.map_some]⟩
          rw [h] at this
          simp at this
      · intro h
        by_contra hne
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
        exact h ⟨w, (cand_legal w hw).1⟩

end DP

theorem part3 : ∀ (d n : ℕ) (x : Vertex d),
    (∀ w, bestTail n x = some w → legalTail n x w ∧
      ∀ v, legalTail n x v → tailLength x v ≤ tailLength x w) ∧
    (bestTail n x = none ↔ ¬ ∃ v, legalTail n x v) := by
  intro d n x
  have key : ∀ v : List (Vertex d), legalTail n x v ↔
      Legal face n x (Finset.univ.erase x) ∅ v := by
    intro v
    simp only [legalTail, Legal, List.nodup_cons, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.notMem_empty, not_false_eq_true, implies_true]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      exact ⟨h1, h3, fun y hy e => h2 (e ▸ hy), h4⟩
    · rintro ⟨h1, h3, h2, h4⟩
      exact ⟨h1, ⟨fun hx => h2 x hx rfl, h3⟩, h4⟩
  have := best_spec (face (d := d)) (fun a b => dist (point a) (point b)) n x
    (Finset.univ.erase x) ∅
  simp only [bestTail, tailLength, key]
  exact this



def L5 : List ℕ := [6, 21, 9, 26, 4, 18, 11, 17, 8, 31, 16, 7, 27, 0, 14, 24, 19, 20, 13, 23, 2, 29, 3, 30, 5, 10, 1, 28, 15, 22, 12, 25]

set_option maxRecDepth 100000 in
lemma L5_nodup : L5.Nodup := nodup_of_B (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L5_F : (List.zipWith (fun a b => (a ^^^ b, a &&& b)) L5 L5.tail).Nodup :=
  nodupF_of_B (d := 5) (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L5_lt : ∀ c ∈ L5, c < 2^5 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L5_K : ∀ i : Fin (2^5-1), wt 5 (L5.getD i 0) (L5.getD (i+1) 0) ∈ ({3, 4, 5} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma L5_c3 : (Finset.univ.filter (fun i : Fin (2^5-1) =>
    wt 5 (L5.getD i 0) (L5.getD (i+1) 0) = 3)).card = 20 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L5_c4 : (Finset.univ.filter (fun i : Fin (2^5-1) =>
    wt 5 (L5.getD i 0) (L5.getD (i+1) 0) = 4)).card = 10 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L5_c5 : (Finset.univ.filter (fun i : Fin (2^5-1) =>
    wt 5 (L5.getD i 0) (L5.getD (i+1) 0) = 5)).card = 1 := by decide +kernel

lemma attained5 : attained 5 (Real.sqrt 5 + 20 + 20*Real.sqrt 3) := by
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have s9 : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine attained_of 5 3 L5 _ (by decide +kernel) (by norm_num) L5_lt L5_nodup L5_F ?_ ?_
  · rw [sum_fiber _ _ L5_K]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [L5_c3, L5_c4, L5_c5]
    norm_num [s4, s9]
    try ring
  · simp only [budget, Finset.sum_range_succ, Finset.sum_range_zero, extra]
    norm_num [s4, s9, show Nat.choose 5 0 = 1 from rfl, show Nat.choose 5 1 = 5 from rfl, show Nat.choose 5 2 = 10 from rfl, show Nat.choose 5 3 = 10 from rfl, show Nat.choose 5 4 = 5 from rfl, show Nat.choose 5 5 = 1 from rfl]
    try ring


def L6 : List ℕ := [10, 48, 29, 43, 23, 56, 4, 26, 55, 32, 19, 14, 51, 44, 7, 49, 47, 28, 33, 31, 37, 11, 21, 59, 1, 38, 17, 45, 20, 39, 58, 3, 60, 9, 62, 8, 54, 24, 15, 34, 12, 35, 22, 61, 6, 63, 36, 30, 5, 18, 13, 16, 41, 50, 25, 42, 52, 2, 57, 46, 27, 0, 53, 40]

set_option maxRecDepth 100000 in
lemma L6_nodup : L6.Nodup := nodup_of_B (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L6_F : (List.zipWith (fun a b => (a ^^^ b, a &&& b)) L6 L6.tail).Nodup :=
  nodupF_of_B (d := 6) (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L6_lt : ∀ c ∈ L6, c < 2^6 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L6_K : ∀ i : Fin (2^6-1), wt 6 (L6.getD i 0) (L6.getD (i+1) 0) ∈ ({4, 5, 6} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma L6_c4 : (Finset.univ.filter (fun i : Fin (2^6-1) =>
    wt 6 (L6.getD i 0) (L6.getD (i+1) 0) = 4)).card = 50 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L6_c5 : (Finset.univ.filter (fun i : Fin (2^6-1) =>
    wt 6 (L6.getD i 0) (L6.getD (i+1) 0) = 5)).card = 12 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L6_c6 : (Finset.univ.filter (fun i : Fin (2^6-1) =>
    wt 6 (L6.getD i 0) (L6.getD (i+1) 0) = 6)).card = 1 := by decide +kernel

lemma attained6 : attained 6 (Real.sqrt 6 + 12*Real.sqrt 5 + 100) := by
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have s9 : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine attained_of 6 4 L6 _ (by decide +kernel) (by norm_num) L6_lt L6_nodup L6_F ?_ ?_
  · rw [sum_fiber _ _ L6_K]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [L6_c4, L6_c5, L6_c6]
    norm_num [s4, s9]
    try ring
  · simp only [budget, Finset.sum_range_succ, Finset.sum_range_zero, extra]
    norm_num [s4, s9, show Nat.choose 6 0 = 1 from rfl, show Nat.choose 6 1 = 6 from rfl, show Nat.choose 6 2 = 15 from rfl, show Nat.choose 6 3 = 20 from rfl, show Nat.choose 6 4 = 15 from rfl, show Nat.choose 6 5 = 6 from rfl, show Nat.choose 6 6 = 1 from rfl]
    try ring


def L7 : List ℕ := [6, 83, 47, 68, 31, 98, 28, 114, 69, 56, 7, 52, 106, 5, 42, 109, 88, 3, 93, 99, 15, 108, 59, 64, 111, 17, 107, 12, 115, 92, 39, 26, 110, 32, 90, 61, 96, 22, 75, 50, 105, 51, 4, 27, 85, 45, 81, 37, 72, 119, 74, 33, 62, 71, 8, 127, 10, 124, 35, 44, 66, 49, 91, 40, 18, 121, 82, 29, 104, 67, 36, 113, 38, 125, 14, 80, 63, 97, 46, 84, 122, 65, 55, 120, 103, 20, 95, 24, 100, 41, 23, 48, 73, 126, 19, 116, 25, 54, 13, 58, 89, 70, 21, 123, 86, 9, 94, 34, 87, 0, 102, 11, 101, 16, 77, 112, 78, 117, 30, 43, 118, 1, 60, 2, 57, 79, 53, 76]

set_option maxRecDepth 100000 in
lemma L7_nodup : L7.Nodup := nodup_of_B (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L7_F : (List.zipWith (fun a b => (a ^^^ b, a &&& b)) L7 L7.tail).Nodup :=
  nodupF_of_B (d := 7) (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L7_lt : ∀ c ∈ L7, c < 2^7 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L7_K : ∀ i : Fin (2^7-1), wt 7 (L7.getD i 0) (L7.getD (i+1) 0) ∈ ({4, 5, 6, 7} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma L7_c4 : (Finset.univ.filter (fun i : Fin (2^7-1) =>
    wt 7 (L7.getD i 0) (L7.getD (i+1) 0) = 4)).card = 28 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L7_c5 : (Finset.univ.filter (fun i : Fin (2^7-1) =>
    wt 7 (L7.getD i 0) (L7.getD (i+1) 0) = 5)).card = 84 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L7_c6 : (Finset.univ.filter (fun i : Fin (2^7-1) =>
    wt 7 (L7.getD i 0) (L7.getD (i+1) 0) = 6)).card = 14 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L7_c7 : (Finset.univ.filter (fun i : Fin (2^7-1) =>
    wt 7 (L7.getD i 0) (L7.getD (i+1) 0) = 7)).card = 1 := by decide +kernel

lemma attained7 : attained 7 (Real.sqrt 7 + 14*Real.sqrt 6 + 84*Real.sqrt 5 + 56) := by
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have s9 : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine attained_of 7 4 L7 _ (by decide +kernel) (by norm_num) L7_lt L7_nodup L7_F ?_ ?_
  · rw [sum_fiber _ _ L7_K]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [L7_c4, L7_c5, L7_c6, L7_c7]
    norm_num [s4, s9]
    try ring
  · simp only [budget, Finset.sum_range_succ, Finset.sum_range_zero, extra]
    norm_num [s4, s9, show Nat.choose 7 0 = 1 from rfl, show Nat.choose 7 1 = 7 from rfl, show Nat.choose 7 2 = 21 from rfl, show Nat.choose 7 3 = 35 from rfl, show Nat.choose 7 4 = 35 from rfl, show Nat.choose 7 5 = 21 from rfl, show Nat.choose 7 6 = 7 from rfl, show Nat.choose 7 7 = 1 from rfl]
    try ring


def L8 : List ℕ := [29, 186, 207, 185, 204, 191, 198, 152, 199, 176, 95, 174, 51, 72, 161, 89, 6, 208, 36, 157, 18, 251, 54, 81, 134, 107, 140, 85, 167, 156, 43, 228, 63, 2, 124, 65, 142, 120, 79, 132, 57, 74, 245, 67, 248, 69, 139, 113, 141, 99, 159, 200, 175, 212, 203, 16, 109, 136, 55, 66, 49, 220, 50, 13, 126, 19, 189, 192, 187, 236, 154, 53, 210, 39, 121, 86, 170, 241, 238, 8, 253, 24, 193, 127, 148, 83, 184, 94, 201, 4, 111, 133, 255, 34, 209, 12, 226, 27, 197, 90, 231, 22, 239, 20, 103, 129, 190, 37, 211, 48, 173, 122, 229, 216, 171, 71, 162, 84, 47, 217, 246, 205, 242, 153, 194, 5, 233, 26, 117, 144, 78, 33, 223, 168, 15, 230, 137, 247, 202, 183, 9, 254, 32, 143, 100, 59, 252, 42, 119, 56, 196, 41, 114, 25, 224, 158, 195, 62, 17, 38, 177, 28, 240, 1, 235, 68, 179, 93, 146, 237, 23, 160, 91, 244, 7, 123, 150, 88, 135, 96, 222, 101, 128, 106, 61, 227, 149, 10, 188, 35, 215, 64, 166, 73, 102, 31, 105, 82, 46, 221, 58, 77, 115, 14, 213, 44, 214, 97, 182, 11, 243, 40, 147, 164, 30, 165, 80, 131, 45, 98, 21, 232, 3, 125, 178, 104, 87, 138, 116, 169, 118, 172, 70, 180, 234, 181, 218, 225, 206, 249, 76, 155, 110, 163, 92, 145, 75, 52, 250, 0, 151, 60, 130, 112, 219, 108]

set_option maxRecDepth 100000 in
lemma L8_nodup : L8.Nodup := nodup_of_B (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L8_F : (List.zipWith (fun a b => (a ^^^ b, a &&& b)) L8 L8.tail).Nodup :=
  nodupF_of_B (d := 8) (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L8_lt : ∀ c ∈ L8, c < 2^8 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L8_K : ∀ i : Fin (2^8-1), wt 8 (L8.getD i 0) (L8.getD (i+1) 0) ∈ ({5, 6, 7, 8} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma L8_c5 : (Finset.univ.filter (fun i : Fin (2^8-1) =>
    wt 8 (L8.getD i 0) (L8.getD (i+1) 0) = 5)).card = 126 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L8_c6 : (Finset.univ.filter (fun i : Fin (2^8-1) =>
    wt 8 (L8.getD i 0) (L8.getD (i+1) 0) = 6)).card = 112 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L8_c7 : (Finset.univ.filter (fun i : Fin (2^8-1) =>
    wt 8 (L8.getD i 0) (L8.getD (i+1) 0) = 7)).card = 16 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L8_c8 : (Finset.univ.filter (fun i : Fin (2^8-1) =>
    wt 8 (L8.getD i 0) (L8.getD (i+1) 0) = 8)).card = 1 := by decide +kernel

lemma attained8 : attained 8 (Real.sqrt 8 + 16*Real.sqrt 7 + 112*Real.sqrt 6 + 126*Real.sqrt 5) := by
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have s9 : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine attained_of 8 5 L8 _ (by decide +kernel) (by norm_num) L8_lt L8_nodup L8_F ?_ ?_
  · rw [sum_fiber _ _ L8_K]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [L8_c5, L8_c6, L8_c7, L8_c8]
    norm_num [s4, s9]
    try ring
  · simp only [budget, Finset.sum_range_succ, Finset.sum_range_zero, extra]
    norm_num [s4, s9, show Nat.choose 8 0 = 1 from rfl, show Nat.choose 8 1 = 8 from rfl, show Nat.choose 8 2 = 28 from rfl, show Nat.choose 8 3 = 56 from rfl, show Nat.choose 8 4 = 70 from rfl, show Nat.choose 8 5 = 56 from rfl, show Nat.choose 8 6 = 28 from rfl, show Nat.choose 8 7 = 8 from rfl, show Nat.choose 8 8 = 1 from rfl]
    try ring


def L9 : List ℕ := [116, 415, 372, 91, 437, 108, 475, 288, 190, 361, 218, 321, 510, 417, 374, 424, 311, 238, 393, 326, 377, 4, 482, 125, 395, 468, 314, 391, 234, 313, 208, 43, 452, 111, 504, 38, 460, 27, 454, 153, 119, 172, 435, 84, 490, 19, 486, 277, 210, 357, 10, 502, 12, 499, 2, 221, 18, 364, 223, 362, 406, 217, 301, 448, 183, 323, 168, 247, 410, 292, 87, 289, 334, 97, 14, 371, 394, 353, 404, 122, 401, 246, 11, 308, 507, 300, 503, 329, 407, 354, 408, 98, 173, 259, 176, 319, 134, 433, 222, 37, 459, 177, 383, 149, 232, 21, 491, 30, 488, 39, 474, 429, 402, 102, 287, 201, 263, 505, 260, 379, 5, 251, 68, 175, 497, 44, 81, 182, 280, 224, 79, 179, 358, 411, 373, 200, 54, 75, 444, 99, 446, 71, 396, 63, 466, 13, 194, 501, 270, 233, 50, 239, 48, 269, 212, 235, 60, 83, 268, 112, 331, 117, 322, 405, 370, 229, 392, 307, 193, 445, 195, 126, 160, 476, 7, 124, 143, 498, 29, 494, 85, 419, 89, 447, 256, 188, 279, 481, 78, 432, 86, 141, 496, 142, 365, 187, 484, 219, 418, 216, 46, 337, 180, 332, 184, 390, 509, 178, 399, 340, 166, 283, 421, 80, 165, 363, 198, 275, 489, 146, 107, 128, 255, 144, 355, 24, 367, 138, 118, 384, 58, 477, 416, 23, 480, 343, 442, 469, 366, 464, 430, 69, 438, 137, 276, 67, 244, 73, 262, 186, 348, 185, 352, 93, 420, 350, 425, 6, 457, 382, 409, 487, 346, 174, 327, 242, 133, 328, 47, 145, 266, 148, 121, 70, 56, 458, 273, 202, 295, 214, 333, 167, 64, 413, 243, 312, 461, 368, 154, 335, 114, 427, 197, 347, 52, 271, 115, 400, 15, 470, 1, 471, 74, 316, 205, 309, 152, 55, 386, 285, 110, 369, 196, 426, 17, 428, 336, 397, 96, 479, 164, 82, 191, 356, 57, 450, 303, 449, 31, 388, 106, 257, 189, 298, 237, 320, 252, 9, 254, 290, 140, 306, 225, 338, 136, 305, 330, 317, 162, 28, 227, 302, 161, 88, 171, 94, 33, 342, 25, 423, 0, 478, 65, 495, 281, 215, 318, 389, 380, 35, 158, 296, 127, 304, 253, 26, 109, 467, 104, 211, 32, 473, 278, 360, 95, 129, 92, 3, 462, 105, 284, 123, 264, 209, 170, 53, 456, 315, 455, 282, 359, 249, 310, 77, 439, 76, 155, 230, 286, 100, 59, 472, 45, 465, 41, 403, 376, 451, 36, 441, 22, 453, 49, 398, 345, 181, 274, 485, 147, 120, 130, 493, 258, 349, 150, 169, 375, 203, 61, 324, 131, 220, 51, 228, 378, 159, 293, 66, 511, 272, 463, 434, 101, 250, 132, 267, 204, 34, 207, 297, 192, 414, 226, 325, 163, 351, 240, 299, 156, 339, 8, 231, 16, 443, 72, 436, 206, 440, 213, 422, 344, 103, 157, 42, 261, 506, 341, 431, 20, 387, 500, 139, 508, 291, 245, 294, 113, 412, 483, 90, 492, 135, 40, 151, 236, 265, 248, 385, 381, 199, 62, 241]

set_option maxRecDepth 100000 in
lemma L9_nodup : L9.Nodup := nodup_of_B (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L9_F : (List.zipWith (fun a b => (a ^^^ b, a &&& b)) L9 L9.tail).Nodup :=
  nodupF_of_B (d := 9) (by decide +kernel)

set_option maxRecDepth 100000 in
lemma L9_lt : ∀ c ∈ L9, c < 2^9 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L9_K : ∀ i : Fin (2^9-1), wt 9 (L9.getD i 0) (L9.getD (i+1) 0) ∈ ({6, 7, 8, 9} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma L9_c6 : (Finset.univ.filter (fun i : Fin (2^9-1) =>
    wt 9 (L9.getD i 0) (L9.getD (i+1) 0) = 6)).card = 348 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L9_c7 : (Finset.univ.filter (fun i : Fin (2^9-1) =>
    wt 9 (L9.getD i 0) (L9.getD (i+1) 0) = 7)).card = 144 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L9_c8 : (Finset.univ.filter (fun i : Fin (2^9-1) =>
    wt 9 (L9.getD i 0) (L9.getD (i+1) 0) = 8)).card = 18 := by decide +kernel

set_option maxRecDepth 100000 in
lemma L9_c9 : (Finset.univ.filter (fun i : Fin (2^9-1) =>
    wt 9 (L9.getD i 0) (L9.getD (i+1) 0) = 9)).card = 1 := by decide +kernel

lemma attained9 : attained 9 (3 + 18*Real.sqrt 8 + 144*Real.sqrt 7 + 348*Real.sqrt 6) := by
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have s9 : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine attained_of 9 6 L9 _ (by decide +kernel) (by norm_num) L9_lt L9_nodup L9_F ?_ ?_
  · rw [sum_fiber _ _ L9_K]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [L9_c6, L9_c7, L9_c8, L9_c9]
    norm_num [s4, s9]
    try ring
  · simp only [budget, Finset.sum_range_succ, Finset.sum_range_zero, extra]
    norm_num [s4, s9, show Nat.choose 9 0 = 1 from rfl, show Nat.choose 9 1 = 9 from rfl, show Nat.choose 9 2 = 36 from rfl, show Nat.choose 9 3 = 84 from rfl, show Nat.choose 9 4 = 126 from rfl, show Nat.choose 9 5 = 126 from rfl, show Nat.choose 9 6 = 84 from rfl, show Nat.choose 9 7 = 36 from rfl, show Nat.choose 9 8 = 9 from rfl, show Nat.choose 9 9 = 1 from rfl]
    try ring


end OMA.X_mo_297911

theorem OMA.solution : type_of% @OMA.S_mo_297911.main :=
  ⟨fun _ _ p hp => OMA.X_mo_297911.simple_iff p hp,
   fun _ _ p hp hs t => OMA.X_mo_297911.budget_bound p hp hs t,
   OMA.X_mo_297911.part3,
   OMA.X_mo_297911.part4,
   OMA.X_mo_297911.attained5,
   OMA.X_mo_297911.attained6,
   OMA.X_mo_297911.attained7,
   OMA.X_mo_297911.attained8,
   OMA.X_mo_297911.attained9⟩
