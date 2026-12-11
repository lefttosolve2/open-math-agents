import OMAStatements.S_mo_168463

/-!
# Splitting names from simultaneous splittings

Credit: @JohnnyHBomb

The construction works through ℵ₁, and also removes every countable
family from the larger cases. At one stage keep a reserve below *each*
condition. Pick a witness above none of the reserves. Separativity lets
us shrink each reserve away from that witness. This requires no lower
bound at a limit stage, since we only make countably many choices.

The remaining problems concern uncountable families. In the regular
case one can use the proper initial segments of any dense enumeration.
In the singular case the formulation allows an increasing cover chosen
to fit the splitters. A maximal antichain combines the local names even
if the whole order has no dense set of size κ.
-/

namespace OMA.R_mo_168463_R1

open Cardinal OMA.S_mo_168463

universe u

/-- Simultaneous splitting of an uncountable family below a regular density. -/
def H1 : Prop :=
  ∀ (κ : Cardinal.{0}), ℵ₁ < κ → κ.IsRegular →
    ∀ (P : Type) [PartialOrder P], Nonempty P → Separative P → UniformDensity P κ →
    ∀ F : Set P, ℵ₀ < #F → #F < κ →
      ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F, CanMeet V p ∧ CanMiss V p

/-- Singular density. Find increasing small families with dense union in
each cone, with a simultaneous splitter at the uncountable stages. -/
def H2 : Prop :=
  ∀ (κ : Cardinal.{0}), ℵ₁ < κ → ¬ κ.IsRegular →
    ∀ (P : Type) [PartialOrder P], Nonempty P → Separative P → UniformDensity P κ →
    ∀ a : P, ∃ F : κ.ord.ToType → Set P, Monotone F ∧
      (∀ p ≤ a, ∃ i, ∃ q ∈ F i, q ≤ p) ∧
      ∀ i, #(F i) < κ ∧ (ℵ₀ < #(F i) →
        ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F i, CanMeet V p ∧ CanMiss V p)

variable {κ : Cardinal.{u}} {P : Type u} [PartialOrder P]

/-- One stage of the construction. If every extension of the selected
reserve contained some reserve, their range restricted to the cone
would be a dense subset of cardinality below κ. -/
lemma advance (sep : Separative P) (den : UniformDensity P κ)
    {I : Type u} (hI : #I < κ) (r : I → P) (i : I) :
    ∃ x : P, ∃ s : I → P, x ≤ r i ∧ s ≤ r ∧ ∀ j, Incompatible (s j) x := by
  classical
  have h : ∃ x ≤ r i, ∀ j, ¬ r j ≤ x := by
    by_contra! bad
    have hd : DenseBelow (r i) (Set.range r ∩ Set.Iic (r i)) := by
      refine ⟨Set.inter_subset_right, fun q hq => ?_⟩
      obtain ⟨j,hj⟩ := bad q hq
      exact ⟨r j, ⟨⟨j,rfl⟩,hj.trans hq⟩, hj⟩
    exact (not_le_of_gt hI) (((den (r i)).2 _ hd).trans
      ((mk_le_mk_of_subset Set.inter_subset_left).trans mk_range_le))
  obtain ⟨x,hx,h⟩ := h
  choose s hs ht using fun j => sep (r j) x (h j)
  exact ⟨x,s,hx,hs,ht⟩

/-- Split a countable family at once. Two tagged occurrences are scheduled
for each member. All selected witnesses are pairwise incompatible. -/
lemma countable_split (sep : Separative P) (den : UniformDensity P κ)
    (F : Set P) (hF : #F < κ) (hc : #F ≤ ℵ₀) :
    ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F, CanMeet V p ∧ CanMiss V p := by
  classical
  rcases F.eq_empty_or_nonempty with he | he
  · subst F
    exact ⟨∅, fun _ _ _ h => h, by simp⟩
  have : Nonempty F := he.to_subtype
  have : Countable F := mk_le_aleph0_iff.mp hc
  obtain ⟨schedule, onto⟩ := exists_surjective_nat (F × Bool)
  choose pick nextR hpick hnext hinc using
    fun (n : ℕ) (r : F → P) => advance sep den hF r (schedule n).1
  let R : ℕ → F → P := Nat.rec (motive := fun _ => F → P) Subtype.val nextR
  let x : ℕ → P := fun n => pick n (R n)
  have anti : Antitone R := antitone_nat_of_succ_le fun n => hnext n (R n)
  have below (n : ℕ) : x n ≤ (schedule n).1.val :=
    (hpick n (R n)).trans (anti (Nat.zero_le n) _)
  have apart (m n : ℕ) (hmn : m < n) : Incompatible (x n) (x m) := by
    rintro ⟨y,hy,hz⟩
    have sub : x n ≤ R (m+1) (schedule n).1 :=
      (hpick n (R n)).trans (anti hmn _)
    exact hinc m (R m) (schedule n).1 ⟨y,hy.trans sub,hz⟩
  refine ⟨{q | ∃ n, (schedule n).2 = true ∧ q ≤ x n}, ?_, ?_⟩
  · rintro u v huv ⟨n, hn, hv⟩
    exact ⟨n,hn,huv.trans hv⟩
  · intro p hp
    obtain ⟨m,hm⟩ := onto (⟨p,hp⟩,true)
    obtain ⟨n,hn⟩ := onto (⟨p,hp⟩,false)
    have hm' := below m
    have hn' := below n
    rw [hm] at hm'
    rw [hn] at hn'
    refine ⟨⟨x m,hm',m,by rw [hm],le_rfl⟩,x n,hn',?_⟩
    rintro y hy ⟨k,hk,hyk⟩
    rcases lt_trichotomy k n with h | h | h
    · exact apart k n h ⟨y,hy,hyk⟩
    · subst k
      simp [hn] at hk
    · exact apart n k h ⟨y,hyk,hy⟩

/-- An increasing cover with dense union lets every cone be split at all
sufficiently late stages, which suffices for arbitrary unbounded X. -/
lemma from_cover (sep : Separative P) (den : UniformDensity P κ) (a : P)
    (F : κ.ord.ToType → Set P) (inc : Monotone F)
    (hd : ∀ p ≤ a, ∃ i, ∃ q ∈ F i, q ≤ p)
    (hs : ∀ i, #(F i) < κ ∧ (ℵ₀ < #(F i) →
        ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F i, CanMeet V p ∧ CanMiss V p)) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p ≤ a,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  classical
  have all (i : κ.ord.ToType) :
      ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F i, CanMeet V p ∧ CanMiss V p := by
    rcases le_or_gt (#(F i)) ℵ₀ with h | h
    · exact countable_split sep den (F i) (hs i).1 h
    · exact (hs i).2 h
  choose U hlu hU using all
  refine ⟨U,hlu,?_⟩
  intro X hX p hp
  obtain ⟨j,q,hq,hqp⟩ := hd p hp
  obtain ⟨i,hi,hji⟩ := hX j
  obtain ⟨⟨x,hx,hpos⟩,⟨y,hy,hneg⟩⟩ := hU i q (inc hji hq)
  exact ⟨⟨i,hi,x,hx.trans hqp,hpos⟩,i,hi,y,hy.trans hqp,hneg⟩

lemma initial_segments (hκ : ℵ₀ ≤ κ) (sep : Separative P) (den : UniformDensity P κ)
    (hbig : ∀ F : Set P, ℵ₀ < #F → #F < κ →
      ∃ V : Set P, IsLowerSet V ∧ ∀ p ∈ F, CanMeet V p ∧ CanMiss V p)
    (a : P) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p ≤ a,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  classical
  obtain ⟨D,hd,hcard⟩ := (den a).1
  obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans hcard.symm)
  let f := fun i => (e i).val
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ
  apply from_cover sep den a (fun i => f '' Set.Iio i)
  · exact fun i j hij => Set.image_mono (Set.Iio_subset_Iio hij)
  · intro p hp
    obtain ⟨q,hq,hqp⟩ := hd.2 p hp
    obtain ⟨i,rfl'⟩ := e.surjective ⟨q,hq⟩
    obtain ⟨j,hij⟩ := exists_gt i
    exact ⟨j,q,⟨i,hij,congrArg Subtype.val rfl'⟩,hqp⟩
  · intro i
    have card : #(Set.Iio i) < κ := by
      simpa using (Cardinal.mk_Iio_lt i (by simp))
    have small : #(f '' Set.Iio i) < κ := lt_of_le_of_lt Cardinal.mk_image_le card
    exact ⟨small,fun h => hbig _ h small⟩

lemma combine (localNames : ∀ a : P,
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p ≤ a,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p)) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  classical
  choose U hlow hu using localNames
  obtain ⟨A,hA,_⟩ := (IsChain.empty (r := @Incompatible P _)).exists_maxChain
  have predense (p : P) : ∃ a ∈ A, ∃ q ≤ p, q ≤ a := by
    by_contra! bad
    have h : IsChain Incompatible (insert p A) := by
      exact hA.1.insert fun b hb _ => Or.inl fun ⟨t,ht,hb'⟩ => bad b hb t ht hb'
    have hp : p ∈ A := (hA.2 h (Set.subset_insert p A)).symm ▸ Set.mem_insert p A
    exact bad p hp p le_rfl le_rfl
  refine ⟨fun i => {q | ∃ a ∈ A, q ≤ a ∧ q ∈ U a i}, ?_, ?_⟩
  · rintro i p q hpq ⟨a,ha,hqa,hq⟩
    exact ⟨a,ha,hpq.trans hqa,hlow a i hpq hq⟩
  · intro X hX p
    obtain ⟨a,ha,q,hqp,hqa⟩ := predense p
    obtain ⟨⟨i,hi,x,hx,hpos⟩,⟨j,hj,y,hy,hneg⟩⟩ := hu a X hX q hqa
    refine ⟨⟨i,hi,x,hx.trans hqp,a,ha,hx.trans hqa,hpos⟩,j,hj,y,hy.trans hqp,?_⟩
    rintro t ht ⟨b,hb,htb,hmem⟩
    have hta := ht.trans (hy.trans hqa)
    by_cases h : a = b
    · subst b
      exact hneg t ht hmem
    rcases hA.1 ha hb h with hn | hn
    · exact hn ⟨t,hta,htb⟩
    · exact hn ⟨t,htb,hta⟩

/-- In particular the original claim holds at both ℵ₀ and ℵ₁. -/
theorem through_aleph_one (hκ : ℵ₀ ≤ κ) (hsmall : κ ≤ ℵ₁)
    (sep : Separative P) (den : UniformDensity P κ) :
    ∃ U : κ.ord.ToType → Set P, (∀ i, IsLowerSet (U i)) ∧
      ∀ X : Set κ.ord.ToType, IsCofinal X → ∀ p : P,
        (∃ i ∈ X, CanMeet (U i) p) ∧ (∃ j ∈ X, CanMiss (U j) p) := by
  apply combine
  apply initial_segments hκ sep den
  intro F hb hF
  exact False.elim (hb.not_ge (lt_aleph_one_iff.mp (hF.trans_le hsmall)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_168463.main := by
  intro h1 h2 κ hk P inst hP sep den
  rcases le_or_gt κ ℵ₁ with h | h
  · exact through_aleph_one hk h sep den
  apply combine
  by_cases hreg : κ.IsRegular
  · exact initial_segments hk sep den (h1 κ h hreg P hP sep den)
  · intro a
    obtain ⟨F,inc,hd,hs⟩ := h2 κ h hreg P hP sep den a
    exact from_cover sep den a F inc hd hs

end OMA.R_mo_168463_R1
