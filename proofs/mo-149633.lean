import OMAStatements.S_mo_149633

namespace OMA.P149633

open OMA.S_mo_149633 Filter
open scoped NNReal ENNReal

structure Walk {n : ℕ} (A : Graph n) (a b : Fin n) where
  len : ℕ
  val : Seq n
  first : val 0 = a
  last : val len = b
  legal : ∀ i < len, (val i,val (i+1)) ∈ A

variable {n : ℕ} {A : Graph n} {a b c : Fin n}

def appendVal (u : Walk A a b) (v : Walk A b c) (i : ℕ) : Fin n :=
  if i < u.len then u.val i else v.val (i-u.len)

lemma avLeft (u : Walk A a b) (v : Walk A b c) {i : ℕ} (hi : i ≤ u.len) :
    appendVal u v i = u.val i := by
  rcases lt_or_eq_of_le hi with h|rfl
  · simp [appendVal,h]
  · simp [appendVal,u.last,v.first]

lemma avRight (u : Walk A a b) (v : Walk A b c) (i : ℕ) :
    appendVal u v (u.len+i) = v.val i := by simp [appendVal]

def join (u : Walk A a b) (v : Walk A b c) : Walk A a c where
  len := u.len+v.len
  val := appendVal u v
  first := (avLeft u v (Nat.zero_le _)).trans u.first
  last := (avRight u v _).trans v.last
  legal i hi := by
    by_cases h : i < u.len
    · rw [avLeft u v h.le,avLeft u v (by omega)]
      exact u.legal i h
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [avRight, Nat.add_assoc, avRight]
      exact v.legal j (by omega)

def hasEdge (u : Walk A a b) (e : Fin n × Fin n) : Prop :=
  ∃ i < u.len, (u.val i,u.val (i+1)) = e

lemma edgeLeft (u : Walk A a b) (v : Walk A b c) {e} (h : hasEdge u e) :
    hasEdge (join u v) e := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,show i < u.len+v.len by omega,?_⟩
  change (appendVal u v i,appendVal u v (i+1)) = e
  rwa [avLeft u v hi.le,avLeft u v (by omega)]

lemma edgeRight (u : Walk A a b) (v : Walk A b c) {e} (h : hasEdge v e) :
    hasEdge (join u v) e := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨u.len+i,show u.len+i < u.len+v.len by omega,?_⟩
  change (appendVal u v (u.len+i),appendVal u v (u.len+i+1)) = e
  rwa [avRight, Nat.add_assoc, avRight]

lemma walks (h : irreducible A) (a b : Fin n) : Nonempty (Walk A a b) := by
  obtain ⟨l,x,h0,hl,hm⟩ := h a b
  exact ⟨⟨l,x,h0,hl,hm⟩⟩

def single {e : Fin n × Fin n} (h : e ∈ A) : Walk A e.1 e.2 where
  len := 1
  val i := if i=0 then e.1 else e.2
  first := by simp
  last := by simp
  legal i hi := by
    obtain rfl : i = 0 := by omega
    simpa using h

lemma coverWalk (h : irreducible A) (a : Fin n) : ∃ u : Walk A a a, ∀ e ∈ A, hasEdge u e := by
  classical
  suffices hh : ∀ s : Graph n, s ⊆ A → ∃ u : Walk A a a, ∀ e ∈ s, hasEdge u e from hh A (fun _ h => h)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨u⟩ := walks h a a
    exact fun _ => ⟨u,by simp⟩
  | @insert e s hn ih =>
    intro hs
    obtain ⟨u,hu⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
    obtain ⟨v⟩ := walks h a e.1
    obtain ⟨z⟩ := walks h e.2 a
    let d := single (hs (Finset.mem_insert_self e s))
    let trip := join (join v d) z
    refine ⟨join u trip,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hh
    · apply edgeRight
      apply edgeLeft
      apply edgeRight
      exact ⟨0,Nat.zero_lt_one,by simp [d,single]⟩
    · exact edgeLeft u trip (hu _ hh)

def window (k : ℕ) (x : Seq n) : Graph n :=
  (Finset.range k).image (fun i => (x i,x (i+1)))

lemma tour (hn : 0 < n) (h : irreducible A) (ha : A.Nonempty) :
    ∃ k : ℕ, ∃ x : Seq n, admissible A x ∧ ∀ t, A ⊆ window k (fun j => x (t+j)) := by
  obtain ⟨u,hu⟩ := coverWalk h ⟨0,hn⟩
  obtain ⟨e,he⟩ := ha
  obtain ⟨i,hi,-⟩ := hu e he
  have hp : 0 < u.len := by omega
  let x : Seq n := fun i => u.val (i % u.len)
  have hop (m : ℕ) : x (m+1) = u.val (m%u.len+1) := by
    have hh := Nat.mod_lt m hp
    change u.val ((m+1)%u.len) = _
    rw [← Nat.mod_add_mod m u.len 1]
    by_cases hm : m%u.len+1 = u.len
    · rw [hm,Nat.mod_self,u.first,u.last]
    · rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨2*u.len,x,fun m => ?_,?_⟩
  · rw [hop]
    exact u.legal _ (Nat.mod_lt _ hp)
  · intro t e he
    obtain ⟨i,hi,hei⟩ := hu e he
    let j := u.len - t % u.len + i
    have ht := Nat.mod_lt t hp
    have hj : (t+j)%u.len = i := by
      rw [← Nat.mod_add_mod t u.len j, show t%u.len+j = u.len+i by dsimp [j]; omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_range.mpr (by dsimp [j]; omega),?_⟩
    change (x (t+j),x (t+(j+1))) = e
    rw [← Nat.add_assoc t j 1,hop]
    change (u.val ((t+j)%u.len),_) = _
    rwa [hj]

def Covers (A : Graph n) (k : ℕ) : Prop :=
  ∃ x : Seq n, admissible A x ∧ ∀ t, A ⊆ window k (fun j => x (t+j))

noncomputable def need (A : Graph n) : ℕ := by
  classical
  exact if h : ∃ k, Covers A k then Nat.find h else 0

noncomputable def width (n : ℕ) : ℕ := Finset.univ.sup (need (n := n))

lemma windowMono {i j : ℕ} (h : i ≤ j) (x : Seq n) : window i x ⊆ window j x :=
  Finset.image_subset_image (Finset.range_mono h)

lemma windowSub (h : admissible A x) (k t : ℕ) : window k (fun j => x (t+j)) ⊆ A := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  simpa [Nat.add_assoc] using h (t+i)

lemma full (hn : 0 < n) (h : irreducible A) (ha : A.Nonempty) :
    ∃ x : Seq n, admissible A x ∧ ∀ t, window (width n) (fun j => x (t+j)) = A := by
  classical
  have ex : ∃ k, Covers A k := tour hn h ha
  have hw : Covers A (need A) := by simpa [need,ex] using Nat.find_spec ex
  obtain ⟨x,hx,hh⟩ := hw
  have hl : need A ≤ width n := Finset.le_sup (f := need) (Finset.mem_univ A)
  exact ⟨x,hx,fun t => Finset.Subset.antisymm (windowSub hx _ _)
    ((hh t).trans (windowMono hl _))⟩

noncomputable def label (A : Graph n) := (Fintype.equivFin (Graph n)) A
noncomputable def rank (A : Graph n) := A.card * Fintype.card (Graph n) + (label A).val

lemma rankLt {A B : Graph n} (h : A.card < B.card) : rank A < rank B := by
  unfold rank
  calc
    _ < A.card * Fintype.card (Graph n) + Fintype.card (Graph n) :=
      Nat.add_lt_add_left (label A).isLt _
    _ = (A.card+1)*Fintype.card (Graph n) := by ring
    _ ≤ B.card * Fintype.card (Graph n) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_add_right _ _

lemma rankInj : Function.Injective (rank (n := n)) := by
  intro A B h
  have hc : A.card = B.card := by
    rcases lt_trichotomy A.card B.card with hl|he|hg
    · exact False.elim ((rankLt hl).ne h)
    · exact he
    · exact False.elim ((rankLt hg).ne h.symm)
  unfold rank at h
  rw [hc] at h
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))

lemma rankMono {A B : Graph n} (h : A ⊆ B) : rank A ≤ rank B := by
  by_cases hh : A = B
  · simp [hh]
  · exact (rankLt (Finset.card_lt_card (lt_of_le_of_ne h hh))).le

noncomputable def score (A : Graph n) : ℕ := (n+1)^(rank A)

lemma scorePos (A : Graph n) : 0 < score A := Nat.pow_pos (by omega)
lemma scoreMono {A B : Graph n} (h : A ⊆ B) : score A ≤ score B :=
  Nat.pow_le_pow_right (by omega) (rankMono h)

lemma scoreGap {A B : Graph n} (h : rank A < rank B) : n * score A < score B := by
  calc
    n * score A < (n+1) * score A := Nat.mul_lt_mul_of_pos_right (by omega) (scorePos A)
    _ = (n+1)^(rank A+1) := by simp [score,pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h

noncomputable def weight (x : Seq n) : ℝ≥0 := score (window (width n) x)

lemma wLocal : localWeight (weight (n := n)) := by
  refine ⟨fun x => by unfold weight; exact_mod_cast scorePos (window (width n) x), width n+1,?_⟩
  intro x y h
  have hh : window (width n) x = window (width n) y := by
    apply Finset.image_congr
    intro i hi
    have := Finset.mem_range.mp hi
    exact Prod.ext (h i (by omega)) (h (i+1) (by omega))
  rw [weight,weight,hh]

noncomputable def growth (A : Graph n) : ℝ≥0∞ :=
  limsup (fun m : ℕ => partitionSum A weight (m+1) ^ (((m+1:ℕ):ℝ)⁻¹)) atTop

lemma upSum (A : Graph n) (m : ℕ) : partitionSum A weight m ≤ ((n * score A : ℕ) : ℝ≥0∞)^m := by
  classical
  unfold partitionSum
  calc
    _ ≤ ∑ _ : Fin m → Fin n, (score A : ℝ≥0∞)^m := by
      apply Finset.sum_le_sum
      intro v _
      refine iSup_le fun x => iSup_le fun h => ?_
      calc
        _ ≤ ∏ _j ∈ Finset.range m, (score A : ℝ≥0∞) := by
          apply Finset.prod_le_prod'
          intro j hj
          change (score (window (width n) (fun t => x (j+t))) : ℝ≥0∞) ≤ _
          exact_mod_cast scoreMono (windowSub h.1 _ _)
        _ = _ := by simp
    _ = _ := by simp [nsmul_eq_mul,mul_pow]

lemma loSum (hn : 0 < n) (h : irreducible A) (ha : A.Nonempty) (m : ℕ) :
    (score A : ℝ≥0∞)^m ≤ partitionSum A weight m := by
  obtain ⟨x,hx,hw⟩ := full hn h ha
  let v : Fin m → Fin n := fun i => x i
  unfold partitionSum
  refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin m → Fin n =>
    ⨆ x : Seq n, ⨆ (_ : admissible A x ∧ ∀ i : Fin m, x i.val = v i),
      ∏ j ∈ Finset.range m, (weight (fun t => x (j+t)) : ℝ≥0∞)) (fun _ _ => bot_le)
    (Finset.mem_univ v))
  refine le_iSup_of_le x (le_iSup_of_le ⟨hx,fun _ => rfl⟩ ?_)
  simp [weight,hw]

lemma upper (A : Graph n) : growth A ≤ (n * score A : ℕ) := by
  apply limsup_le_of_le (by isBoundedDefault)
  apply Eventually.of_forall
  intro m
  exact (ENNReal.rpow_le_rpow (upSum A (m+1)) (by positivity)).trans
    (ENNReal.pow_rpow_inv_natCast (by omega) _).le

lemma lower (hn : 0 < n) (h : irreducible A) (ha : A.Nonempty) : (score A : ℝ≥0∞) ≤ growth A := by
  apply le_limsup_of_frequently_le'
  apply Filter.Eventually.frequently
  apply Eventually.of_forall
  intro m
  exact (ENNReal.pow_rpow_inv_natCast (by omega : m+1 ≠ 0) _).symm.le.trans
    (ENNReal.rpow_le_rpow (loSum hn h ha (m+1)) (by positivity))

lemma emptyGrowth : growth (∅ : Graph n) = 0 := by
  have hn (x : Seq n) : ¬ admissible (∅ : Graph n) x := fun h => Finset.notMem_empty _ (h 0)
  have hz (m : ℕ) : (0 : ℝ≥0∞) ^ (((m:ℝ)+1)⁻¹) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
  simp [growth,partitionSum,hn,hz]

lemma separate (hn : 0 < n) {A B : Graph n} (ha : irreducible A) (hb : irreducible B)
    (h : rank A < rank B) (he : growth A = growth B) : False := by
  rcases B.eq_empty_or_nonempty with hB|hB
  · subst B
    rcases A.eq_empty_or_nonempty with hA|hA
    · simp [hA] at h
    · have hz := lower hn ha hA
      rw [he,emptyGrowth] at hz
      exact (not_lt_of_ge hz) (by exact_mod_cast scorePos A)
  · have hl := lower hn hb hB
    rw [← he] at hl
    have hbad := hl.trans (upper A)
    exact (not_lt_of_ge hbad) (by exact_mod_cast scoreGap h)

end OMA.P149633

open OMA.S_mo_149633 OMA.P149633 in
theorem OMA.solution : type_of% @OMA.S_mo_149633.main := by
  intro n hn
  refine ⟨weight,wLocal,?_⟩
  intro A B ha hb hp
  have he : growth A = growth B := ENNReal.log_injective hp
  rcases lt_trichotomy (rank A) (rank B) with h|h|h
  · exact False.elim (separate hn ha hb h he)
  · exact rankInj h
  · exact False.elim (separate hn hb ha h he.symm)

