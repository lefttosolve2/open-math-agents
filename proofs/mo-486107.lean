import OMAStatements.S_mo_486107

open scoped BigOperators Pointwise
open OMA.S_mo_486107
open MvPolynomial
namespace OMA.Multi

def row {d : ℕ} (a : Fin d → ℕ) : ℕ := ∑ j, a j
abbrev Exp {k : ℕ} (r : Fin k → ℕ) := (i : Fin k) → Fin (r i) → ℕ
def deg {k : ℕ} {r : Fin k → ℕ} (a : Exp r) : Fin k → ℕ := fun i => row (a i)

theorem deg_add {k : ℕ} {r : Fin k → ℕ} (a b : Exp r) : deg (a + b) = deg a + deg b := by
  funext i
  simp [deg, row, Finset.sum_add_distrib]

def val {A : Type} [CommRing A] {k : ℕ} {r : Fin k → ℕ}
    (g : (i : Fin k) → Fin (r i) → A) (a : Exp r) : A := ∏ i, ∏ j, g i j ^ a i j

theorem val_add {A : Type} [CommRing A] {k : ℕ} {r : Fin k → ℕ}
    (g : (i : Fin k) → Fin (r i) → A) (a b : Exp r) : val g (a + b) = val g a * val g b := by
  simp [val, pow_add, Finset.prod_mul_distrib]

theorem row_le {d : ℕ} (a : Fin d → ℕ) (j : Fin d) : a j ≤ row a := by
  exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

instance rowFinite {d : ℕ} (t : ℕ) : Finite {a : Fin d → ℕ // row a = t} := by
  let f : {a : Fin d → ℕ // row a = t} → (Fin d → Fin (t+1)) :=
    fun a j => ⟨a.val j, Nat.lt_succ_of_le (by simpa only [a.property] using row_le a.val j)⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j)))

abbrev Fiber {k : ℕ} (r : Fin k → ℕ) (u : Fin k → ℕ) := {a : Exp r // deg a = u}

instance fiberFinite {k : ℕ} (r u : Fin k → ℕ) : Finite (Fiber r u) := by
  let f : Fiber r u → ((i : Fin k) → {a : Fin (r i) → ℕ // row a = u i}) :=
    fun a i => ⟨a.val i, congrFun a.property i⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

abbrev lexed {k : ℕ} {r : Fin k → ℕ} (a : Exp r) : Lex ((i : Fin k) → Lex (Fin (r i) → ℕ)) :=
  toLex (fun i => toLex (a i))

theorem lexed_injective {k : ℕ} {r : Fin k → ℕ} : Function.Injective (@lexed k r) := by
  intro a b h
  funext i
  exact congrArg ofLex (congrFun (congrArg ofLex h) i)

theorem lexed_add_lt {k : ℕ} {r : Fin k → ℕ} {a b : Exp r} (h : lexed a < lexed b) (c : Exp r) :
    lexed (a+c) < lexed (b+c) := by
  rcases h with ⟨i, hp, j, hq, hj⟩
  refine ⟨i, fun l hl => congrArg (fun z => toLex (ofLex z + c l)) (hp l hl), j, ?_, ?_⟩
  · exact fun l hl => congrArg (· + c i l) (hq l hl)
  · exact Nat.add_lt_add_right hj _

theorem mem_setprod {A ι : Type} [CommMonoid A] [DecidableEq ι] (s : Finset ι) (S : ι → Set A) (x : A) :
    x ∈ ∏ i ∈ s, S i ↔ ∃ f : ι → A, (∀ i ∈ s, f i ∈ S i) ∧ (∏ i ∈ s, f i) = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp [Set.mem_one, eq_comm]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Set.mem_mul, ih]
    constructor
    · rintro ⟨a, ha, b, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨Function.update f i a, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using ha
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
          exact hf j hj
      · rw [Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f i, hf i (Finset.mem_insert_self _ _), _, ⟨f, fun j hj => hf j (Finset.mem_insert_of_mem hj), rfl⟩, rfl⟩

theorem row_span {A : Type} [CommRing A] {d : ℕ} (g : Fin d → A) (t : ℕ) :
    Ideal.span (Set.range g) ^ t = Ideal.span {x | ∃ a : Fin d → ℕ, row a = t ∧ (∏ j, g j ^ a j) = x} := by
  classical
  have hm (j : Fin d) : (∏ i, g i ^ (Pi.single j 1 : Fin d → ℕ) i) = g j := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hs (a : Fin d → ℕ) (j : Fin d) : row (a + Pi.single j 1) = row a + 1 := by
    simp [row, Pi.single_apply, Finset.sum_add_distrib]
  have hp (a : Fin d → ℕ) (j : Fin d) :
      (∏ i, g i ^ ((a + Pi.single j 1 : Fin d → ℕ) i)) = (∏ i, g i ^ a i) * g j := by
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hm]
  induction t with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, ← Ideal.span_singleton_one]
    congr 1
    ext x
    constructor
    · intro hx
      have : x = 1 := hx
      subst x
      exact ⟨0, by simp [row], by simp⟩
    · rintro ⟨a, ha, rfl⟩
      have hz (j : Fin d) : a j = 0 := Nat.eq_zero_of_le_zero (by simpa [ha] using row_le a j)
      simp [hz]
  | succ t ih =>
    rw [pow_succ, ih, Ideal.span_mul_span]
    congr 1
    ext x
    simp only [Set.mem_mul, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨a + Pi.single j 1, (hs a j).trans (by rw [ha]), hp a j⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j,hj⟩ : ∃ j, 0 < a j := by
        by_contra! hn
        simp [row, fun j => Nat.eq_zero_of_le_zero (hn j)] at ha
      let b := a - Pi.single j 1
      have hab : a = b + Pi.single j 1 := by
        funext i
        change a i = a i - (Pi.single j 1 : Fin d → ℕ) i + (Pi.single j 1 : Fin d → ℕ) i
        by_cases h : i = j
        · subst i; simp [Nat.sub_add_cancel hj]
        · simp [h]
      have he : row a = row b + 1 := by
        conv_lhs => rw [hab]
        exact hs b j
      refine ⟨_, ⟨b, by omega, rfl⟩, _, ⟨j,rfl⟩, ?_⟩
      conv_rhs => rw [hab]
      exact (hp b j).symm

theorem component_span {A : Type} [CommRing A] {k : ℕ} {r : Fin k → ℕ}
    (g : (i : Fin k) → Fin (r i) → A) (J : Fin k → Ideal A)
    (hg : ∀ i, J i = Ideal.span (Set.range (g i))) (u : Fin k → ℕ) :
    component J u = Ideal.span (Set.range (fun a : Fiber r u => val g a.val)) := by
  classical
  unfold component
  simp_rw [hg, row_span]
  rw [Ideal.prod_span]
  congr 1
  ext x
  rw [mem_setprod]
  simp only [Finset.mem_univ, true_implies, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨f,hf,rfl⟩
    choose a ha hv using hf
    exact ⟨⟨a, funext ha⟩, Finset.prod_congr rfl fun i _ => hv i⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_, fun i => ⟨a.val i, congrFun a.property i, rfl⟩, rfl⟩

set_option maxHeartbeats 500000 in
theorem local_length {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (hI : I.radical = IsLocalRing.maximalIdeal A) : Module.length A (A ⧸ I) ≠ ⊤ := by
  have : Ring.KrullDimLE 0 (A ⧸ I) := Ring.KrullDimLE.mk₀ fun K hK => by
    let f := Ideal.Quotient.mk I
    let L := Ideal.comap f K
    have : L.IsPrime := Ideal.comap_isPrime f K
    have hIL : I ≤ L := by
      intro x hx
      change f x ∈ K
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact K.zero_mem
    have hML : IsLocalRing.maximalIdeal A ≤ L := by
      rw [← hI, ← Ideal.IsPrime.radical (inferInstance : L.IsPrime)]
      exact Ideal.radical_mono hIL
    obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal K hK.ne_top
    have hLM := Ideal.comap_mono (f := f) hKM
    have hMT : Ideal.comap f M ≠ ⊤ := by
      intro he
      have hm : (1 : A) ∈ Ideal.comap f M := by rw [he]; trivial
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M (by simpa [f] using hm) isUnit_one)
    have heq : L = Ideal.comap f M := le_antisymm hLM ((IsLocalRing.le_maximalIdeal hMT).trans hML)
    have h := congrArg (Ideal.map f) heq
    rw [Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective K,
      Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective M] at h
    exact h ▸ hM
  have : IsArtinianRing (A ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  rw [Module.length_eq_of_surjective (R := A ⧸ I) (M := A ⧸ I) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

section
variable {A M α : Type} [CommRing A] [AddCommGroup M] [Module A M] [LinearOrder α]

theorem add_generator (S : Submodule A M) (x : M) :
    Module.length A (S ⊔ Submodule.span A {x} : Submodule A M) =
      Module.length A S + Module.length A (A ⧸ LinearMap.ker (S.mkQ.comp (LinearMap.toSpanSingleton A M x))) := by
  let T := S ⊔ Submodule.span A {x}
  let f : S →ₗ[A] T := Submodule.inclusion le_sup_left
  let q : T →ₗ[A] M ⧸ S := S.mkQ.comp T.subtype
  have hr : LinearMap.range q = LinearMap.range (S.mkQ.comp (LinearMap.toSpanSingleton A M x)) := by
    dsimp only [q, T]
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
    rw [LinearMap.range_comp, LinearMap.span_singleton_eq_range]
  have he : Function.Exact f q.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
    ext y
    change (q y = 0) ↔ y ∈ LinearMap.range f
    constructor
    · intro h
      have hmem : (y : M) ∈ S := (Submodule.Quotient.mk_eq_zero S).mp h
      exact ⟨⟨y, hmem⟩, rfl⟩
    · rintro ⟨z,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero S).mpr z.property
  change Module.length A T = _
  rw [Module.length_eq_add_of_exact f q.rangeRestrict (Submodule.inclusion_injective _)
    (LinearMap.surjective_rangeRestrict _) he]
  rw [hr, (LinearMap.quotKerEquivRange _).length_eq]

def pref (g : α → M) (s : Finset α) : Submodule A M := Submodule.span A (g '' (↑s : Set α))

noncomputable def wlen (g : α → M) (s : Finset α) (a : α) : ℕ∞ :=
  Module.length A (A ⧸ LinearMap.ker ((pref (A := A) g (s.filter (· < a))).mkQ.comp (LinearMap.toSpanSingleton A M (g a))))

theorem pref_insert (g : α → M) (s : Finset α) (a : α) :
    pref (A := A) g (insert a s) = pref (A := A) g s ⊔ Submodule.span A {g a} := by
  have he : g '' (↑(insert a s) : Set α) = {g a} ∪ g '' (↑s : Set α) := by
    ext x
    simp only [Finset.coe_insert, Set.mem_image, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, rfl | hb, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b,hb,rfl⟩
    · rintro (rfl | ⟨b,hb,rfl⟩)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr hb, rfl⟩
  simp only [pref, he, Submodule.span_union, sup_comm]

theorem length_pref (g : α → M) (s : Finset α) : Module.length A (pref (A := A) g s) = ∑ a ∈ s, wlen (A := A) g s a := by
  induction s using Finset.induction_on_max with
  | empty => rw [pref, Finset.coe_empty, Set.image_empty, Submodule.span_empty, Module.length_bot, Finset.sum_empty]
  | insert a s h ih =>
    have hna : a ∉ s := fun ha => (lt_irrefl a) (h a ha)
    have hfa : (insert a s).filter (· < a) = s := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hb, hb'⟩
        · exact (lt_irrefl _ hb').elim
        · exact hb
      · exact fun hb => ⟨Or.inr hb, h b hb⟩
    rw [pref_insert, add_generator, Finset.sum_insert hna, add_comm (wlen _ _ _), ih, wlen, hfa]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    unfold wlen
    rw [Finset.filter_insert, if_neg (not_lt_of_ge (h b hb).le)]
end

section
variable {A : Type} [CommRing A] {k : ℕ} {r : Fin k → ℕ}
variable (g : (i : Fin k) → Fin (r i) → A) (I : Ideal A) (J : Fin k → Ideal A)

def lower (a : Exp r) : Ideal A :=
  Ideal.span {x | ∃ b : Exp r, deg b = deg a ∧ lexed b < lexed a ∧ val g b = x}

def coeff (a : Exp r) : Ideal A :=
  Submodule.comap (LinearMap.toSpanSingleton A A (val g a)) (I * component J (deg a) ⊔ lower g a)

theorem component_add (u v : Fin k → ℕ) : component J (u+v) = component J u * component J v := by
  simp [component, pow_add, Finset.prod_mul_distrib]

theorem coeff_ge (hs : ∀ u, component J u = Ideal.span (Set.range (fun a : Fiber r u => val g a.val)))
    (a : Exp r) : I ≤ coeff g I J a := by
  intro x hx
  have hv : val g a ∈ component J (deg a) := by rw [hs]; exact Ideal.subset_span ⟨⟨a,rfl⟩,rfl⟩
  exact Submodule.mem_sup_left (Ideal.mul_mem_mul hx hv)

theorem coeff_inc (hs : ∀ u, component J u = Ideal.span (Set.range (fun a : Fiber r u => val g a.val))) :
    Monotone (coeff g I J) := by
  intro a b hab
  let c := b - a
  have hbc : b = a + c := by
    funext i j
    exact (Nat.add_sub_of_le (hab i j)).symm
  rw [hbc]
  have hv : val g c ∈ component J (deg c) := by rw [hs]; exact Ideal.subset_span ⟨⟨c,rfl⟩,rfl⟩
  let G : Ideal A := Submodule.comap (LinearMap.toSpanSingleton A A (val g c))
    (I * component J (deg (a+c)) ⊔ lower g (a+c))
  have hG : I * component J (deg a) ⊔ lower g a ≤ G := by
    apply sup_le
    · intro x hx
      change x * val g c ∈ I * component J (deg (a+c)) ⊔ lower g (a+c)
      apply Submodule.mem_sup_left
      rw [deg_add, component_add, ← mul_assoc]
      exact Ideal.mul_mem_mul hx hv
    · apply Ideal.span_le.mpr
      rintro _ ⟨d, hd, hlt, rfl⟩
      change val g d * val g c ∈ I * component J (deg (a+c)) ⊔ lower g (a+c)
      apply Submodule.mem_sup_right
      rw [← val_add]
      exact Ideal.subset_span ⟨d+c, by simp [deg_add, hd], lexed_add_lt hlt _, rfl⟩
  intro x hx
  have hh := hG hx
  change (x * val g a) * val g c ∈ I * component J (deg (a+c)) ⊔ lower g (a+c) at hh
  change x * val g (a+c) ∈ I * component J (deg (a+c)) ⊔ lower g (a+c)
  simpa only [val_add, mul_assoc] using hh

theorem quotient_length_mono {K L : Ideal A} (h : K ≤ L) :
    Module.length A (A ⧸ L) ≤ Module.length A (A ⧸ K) :=
  Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

set_option maxHeartbeats 900000 in
theorem length_fiber (hs : ∀ u, component J u = Ideal.span (Set.range (fun a : Fiber r u => val g a.val)))
    (u : Fin k → ℕ) :
    letI := Fintype.ofFinite (Fiber r u)
    Module.length A (Piece I J u) = ∑ a : Fiber r u, Module.length A (A ⧸ coeff g I J a.val) := by
  classical
  letI := Fintype.ofFinite (Fiber r u)
  let O : LinearOrder (Fiber r u) := LinearOrder.lift' (fun a : Fiber r u => lexed a.val)
    (fun _ _ h => Subtype.ext (lexed_injective h))
  letI : LinearOrder (Fiber r u) := O
  letI : LT (Fiber r u) := O.toLT
  let Q : Submodule A A := I * component J u
  let f : Fiber r u → A ⧸ Q := fun a => Q.mkQ (val g a.val)
  let L : component J u →ₗ[A] A ⧸ Q := Q.mkQ.comp (component J u).subtype
  have hr : LinearMap.range L = pref (A := A) f Finset.univ := by
    dsimp only [L]
    rw [LinearMap.range_comp, Submodule.range_subtype, hs u]
    change Submodule.map Q.mkQ (Submodule.span A _) = _
    rw [Submodule.map_span]
    unfold pref
    congr 1
    ext x
    simp [f]
  have hk : LinearMap.ker L = Submodule.comap (component J u).subtype Q := by
    dsimp only [L]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have he : Module.length A (Piece I J u) = Module.length A (pref (A := A) f Finset.univ) := by
    rw [← hr, ← (LinearMap.quotKerEquivRange L).length_eq, hk]
  rw [he, length_pref]
  apply Finset.sum_congr rfl
  intro a _
  have hm : pref (A := A) f (Finset.univ.filter (· < a)) = Submodule.map Q.mkQ (lower g a.val) := by
    unfold pref lower
    change _ = Submodule.map Q.mkQ (Submodule.span A _)
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      have hb' : b < a := (Finset.mem_filter.mp hb).2
      exact ⟨val g b.val, ⟨b.val, b.property.trans a.property.symm, hb', rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b,hb,hl,rfl⟩,rfl⟩
      exact ⟨⟨b,hb.trans a.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩, rfl⟩
  unfold wlen
  rw [hm]
  have hka : LinearMap.ker ((Submodule.map Q.mkQ (lower g a.val)).mkQ.comp
      (LinearMap.toSpanSingleton A (A ⧸ Q) (f a))) = coeff g I J a.val := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    change (Submodule.map Q.mkQ (lower g a.val)).mkQ (x • Q.mkQ (val g a.val)) = 0 ↔ _
    rw [← map_smul, ← LinearMap.comp_apply, ← LinearMap.mem_ker, LinearMap.ker_comp,
      Submodule.ker_mkQ, Submodule.comap_map_mkQ]
    simp only [coeff, a.property, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Q]
  rw [hka]
end

theorem small_witness {α : Type} [PartialOrder α] [WellQuasiOrderedLE α] (S : Set α) :
    ∃ s : Finset α, (↑s : Set α) ⊆ S ∧ ∀ a ∈ S, ∃ b ∈ s, b ≤ a := by
  classical
  let T := {a ∈ S | ∀ b ∈ S, b ≤ a → a ≤ b}
  have hAT : IsAntichain (· ≤ ·) T := by
    intro a ha b hb hn hab
    exact hn (le_antisymm hab (hb.2 a ha.1 hab))
  have hfin := hAT.finite_of_wellQuasiOrdered ((wellQuasiOrderedLE_def α).mp inferInstance)
  refine ⟨hfin.toFinset, fun a ha => (hfin.mem_toFinset.mp ha).1, ?_⟩
  intro a ha
  have hw : WellFounded ((· < ·) : α → α → Prop) := (wellQuasiOrderedLE_iff.mp (inferInstance : WellQuasiOrderedLE α)).1.wf
  induction a using hw.induction with
  | h a ih =>
    by_cases hat : a ∈ T
    · exact ⟨a,hfin.mem_toFinset.mpr hat,le_rfl⟩
    · have : ∃ b ∈ S, b < a := by
        by_contra! h
        apply hat
        refine ⟨ha, fun b hb hba => ?_⟩
        by_contra h'
        exact h b hb (lt_of_le_not_ge hba h')
      obtain ⟨b,hb,hba⟩ := this
      obtain ⟨c,hc,hcb⟩ := ih b hba hb
      exact ⟨c,hc,hcb.trans hba.le⟩

abbrev Pattern {k : ℕ} (r : Fin k → ℕ) (T : ℕ) := (i : Fin k) → Fin (r i) → Fin (T+1)

def clip {k : ℕ} {r : Fin k → ℕ} (T : ℕ) (a : Exp r) : Pattern r T :=
  fun i j => ⟨min (a i j) T, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem truncate {k : ℕ} {r : Fin k → ℕ} (w : Exp r → ℕ) (hw : Antitone w) :
    ∃ T : ℕ, ∀ a, w (fun i j => (clip T a i j).val) = w a := by
  classical
  choose s hs hcover using fun t : Fin (w 0 + 1) => small_witness {a : Exp r | w a ≤ t.val}
  let v (a : Exp r) := Finset.univ.sup fun i : Fin k => Finset.univ.sup (a i)
  let T : ℕ := Finset.univ.sup fun t : Fin (w 0 + 1) => (s t).sup v
  refine ⟨T, fun a => le_antisymm ?_ (hw fun i j => min_le_left _ _)⟩
  have hwa : w a ≤ w 0 := hw fun i j => Nat.zero_le _
  let t : Fin (w 0 + 1) := ⟨w a, Nat.lt_succ_of_le hwa⟩
  obtain ⟨b,hb,hba⟩ := hcover t a (le_refl (w a))
  have hbt (i : Fin k) (j : Fin (r i)) : b i j ≤ T := by
    have h₁ : b i j ≤ Finset.univ.sup (b i) := Finset.le_sup (Finset.mem_univ j)
    have h₂ : Finset.univ.sup (b i) ≤ v b := Finset.le_sup (f := fun i => Finset.univ.sup (b i)) (Finset.mem_univ i)
    have h₃ : v b ≤ (s t).sup v := Finset.le_sup hb
    have h₄ : (s t).sup v ≤ T := Finset.le_sup (f := fun t => (s t).sup v) (Finset.mem_univ t)
    exact h₁.trans (h₂.trans (h₃.trans h₄))
  exact (hw fun i j => le_min (hba i j) (hbt i j)).trans (hs t hb)

abbrev BoxRow {d : ℕ} (T : ℕ) (b : Fin d → Fin (T+1)) (u : ℕ) :=
  {a : Fin d → ℕ // row a = u ∧ ∀ j, min (a j) T = (b j).val}

instance boxFinite {d : ℕ} (T : ℕ) (b : Fin d → Fin (T+1)) (u : ℕ) : Finite (BoxRow T b u) :=
  Finite.of_injective (fun a : BoxRow T b u => (⟨a.val, a.property.1⟩ : {a : Fin d → ℕ // row a = u}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {a : Fin d → ℕ // row a = u} => z.val) h))

theorem row_box {d : ℕ} (T : ℕ) (b : Fin d → Fin (T+1)) :
    let D : Type := {j : Fin d // (b j).val = T}
    ∀ u, (∑ j, (b j).val) ≤ u →
    Nat.card (BoxRow T b u) = Nat.card {f : D → ℕ // ∑ j, f j = u - ∑ j, (b j).val} := by
  classical
  dsimp only
  intro u hu
  let D := {j : Fin d // (b j).val = T}
  have hsum (f : D → ℕ) :
      (∑ j : Fin d, if hj : (b j).val = T then f ⟨j,hj⟩ else 0) = ∑ j : D, f j := by
    let F (j : Fin d) := if hj : (b j).val = T then f ⟨j,hj⟩ else 0
    change ∑ j, F j = ∑ j : D, f j
    calc
      _ = ∑ j ∈ Finset.univ.filter (fun j => (b j).val = T), F j := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (by intro j _; by_cases hj : (b j).val = T <;> simp [F, hj])
      _ = ∑ j : D, F j.val := Finset.sum_subtype _ (by simp) _
      _ = _ := Finset.sum_congr rfl (by intro j _; simp [F, j.property])
  have hlow (a : BoxRow T b u) (j : Fin d) : (b j).val ≤ a.val j := (a.property.2 j) ▸ min_le_left _ _
  have hfix (a : BoxRow T b u) (j : Fin d) (hj : (b j).val ≠ T) : a.val j = (b j).val := by
    have h := a.property.2 j
    by_cases hh : a.val j ≤ T
    · simpa [min_eq_left hh] using h
    · rw [min_eq_right (by omega)] at h
      exact (hj h.symm).elim
  have hre (a : BoxRow T b u) (j : Fin d) :
      (b j).val + (if _ : (b j).val = T then a.val j - (b j).val else 0) = a.val j := by
    split <;> rename_i h
    · exact Nat.add_sub_of_le (hlow a j)
    · simp [hfix a j h]
  apply Nat.card_congr
  refine {
    toFun := fun a => ⟨fun j => a.val j.val - (b j.val).val, ?_⟩
    invFun := fun f => ⟨fun j => (b j).val + if hj : (b j).val = T then f.val ⟨j,hj⟩ else 0, ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hre a j)
    rw [Finset.sum_add_distrib, hsum (fun j : D => a.val j.val - (b j.val).val)] at h
    have hh := h.trans a.property.1
    simpa only [Nat.add_sub_cancel_left] using congrArg (fun n : ℕ => n - ∑ j, (b j).val) hh
  · simp only [row, Finset.sum_add_distrib, hsum]
    rw [f.property, Nat.add_sub_of_le hu]
  · intro j
    dsimp only
    split <;> rename_i hj
    · rw [min_eq_right] <;> omega
    · simp [min_eq_left (Nat.le_of_lt_succ (b j).isLt)]
  · intro a
    exact Subtype.ext (funext fun j => hre a j)
  · intro f
    apply Subtype.ext
    funext j
    simp [j.property]

theorem count_poly {ι : Type} (i : ι) (s D : ℕ) :
    ∃ p : MvPolynomial ι ℚ, ∀ (u : ι → ℕ), s < u i →
      eval (fun j => (u j : ℚ)) p = (((D + (u i - s) - 1).choose (u i - s)) : ℚ) := by
  classical
  cases D with
  | zero =>
    refine ⟨0, fun u hu => ?_⟩
    have h : u i - s - 1 < u i - s := by omega
    simp [Nat.choose_eq_zero_of_lt h]
  | succ D =>
    refine ⟨C ((D.factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range D, (X i - C (s : ℚ) + C (D : ℚ) - C (j : ℚ)), fun u hu => ?_⟩
    have hD : D + 1 + (u i - s) - 1 = (u i - s) + D := by omega
    have hs : (u i - s + D).choose (u i - s) = (u i - s + D).choose D := by
      simpa only [Nat.add_sub_cancel_left] using (Nat.choose_symm (show u i - s ≤ u i - s + D by omega)).symm
    rw [hD, hs]
    have hc : ∀ n d : ℕ, d ≤ n → (n.descFactorial d : ℚ) = ∏ j ∈ Finset.range d, ((n : ℚ) - (j : ℚ)) := by
      intro n d
      induction d with
      | zero => simp
      | succ d ih =>
        intro h
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), ih (by omega), Finset.prod_range_succ, mul_comm]
    have h := hc (u i - s + D) D (by omega)
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
    simp only [map_mul, map_prod, map_sub, map_add, eval_C, eval_X, Nat.cast_add, Nat.cast_sub (le_of_lt hu)] at h ⊢
    rw [← h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

set_option maxHeartbeats 1000000 in
theorem weighted_poly {k : ℕ} {r : Fin k → ℕ} (w : Exp r → ℕ) (T : ℕ)
    (hw : ∀ a, w (fun i j => (clip T a i j).val) = w a) :
    ∃ (P : MvPolynomial (Fin k) ℚ) (B : ℕ), ∀ u, (∀ i, B ≤ u i) →
      letI := Fintype.ofFinite (Fiber r u)
      eval (fun i => (u i : ℚ)) P = ∑ a : Fiber r u, (w a.val : ℚ) := by
  classical
  letI := Classical.decEq (Pattern r T)
  let s (b : Pattern r T) (i : Fin k) := ∑ j, (b i j).val
  let D (b : Pattern r T) (i : Fin k) := {j : Fin (r i) // (b i j).val = T}
  let W (b : Pattern r T) := w (fun i j => (b i j).val)
  choose p hp using fun (b : Pattern r T) (i : Fin k) => count_poly i (s b i) (Fintype.card (D b i))
  let B := (Finset.univ.sup fun i : Fin k => r i * T) + 1
  refine ⟨∑ b : Pattern r T, C (W b : ℚ) * ∏ i, p b i, B, ?_⟩
  intro u hu
  letI := Fintype.ofFinite (Fiber r u)
  let F (a : Fiber r u) := clip T a.val
  letI (b : Pattern r T) (i : Fin k) : Fintype (BoxRow T (b i) (u i)) := Fintype.ofFinite _
  let e (b : Pattern r T) : {a : Fiber r u // F a = b} ≃ ((i : Fin k) → BoxRow T (b i) (u i)) := {
    toFun := fun a i => ⟨a.val.val i, congrFun a.val.property i, fun j => congrArg Fin.val (congrFun (congrFun a.property i) j)⟩
    invFun := fun a => ⟨⟨fun i => (a i).val, funext fun i => (a i).property.1⟩,
      funext fun i => funext fun j => Fin.ext ((a i).property.2 j)⟩
    left_inv := fun a => Subtype.ext (Subtype.ext (funext fun _ => rfl))
    right_inv := fun a => funext fun i => Subtype.ext rfl }
  have hlt (b : Pattern r T) (i : Fin k) : s b i < u i := by
    have h₁ : s b i ≤ r i * T := by
      calc
        _ ≤ ∑ _ : Fin (r i), T := Finset.sum_le_sum (fun j _ => Nat.le_of_lt_succ (b i j).isLt)
        _ = _ := by simp
    have h₂ := Finset.le_sup (f := fun i : Fin k => r i * T) (Finset.mem_univ i)
    have h₃ := hu i
    dsimp [B] at h₃
    omega
  calc
    _ = ∑ b : Pattern r T, ∑ a : {a : Fiber r u // F a = b}, (W (F a.val) : ℚ) := by
      simp only [map_sum, map_mul, map_prod, eval_C]
      apply Finset.sum_congr rfl
      intro b _
      have hh (a : {a : Fiber r u // F a = b}) : W (F a.val) = W b := congrArg W a.property
      simp only [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_comm (Fintype.card _ : ℚ), Fintype.card_congr (e b), Fintype.card_pi, Nat.cast_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [hp b i u (hlt b i)]
      norm_cast
      rw [← Nat.card_eq_fintype_card (α := BoxRow T (b i) (u i)), row_box T (b i) (u i) (le_of_lt (hlt b i))]
      rw [← Nat.card_congr (Sym.equivNatSumOfFintype (D b i) (u i - s b i)), Nat.card_eq_fintype_card (α := Sym (D b i) (u i - s b i)), Sym.card_sym_eq_choose]
    _ = ∑ a : Fiber r u, (W (F a) : ℚ) := Fintype.sum_fiberwise F (fun a : Fiber r u => (W (F a) : ℚ))
    _ = _ := Finset.sum_congr rfl (fun a _ => by exact_mod_cast hw a.val)

theorem finite_generators {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    ∃ d : ℕ, ∃ g : Fin d → A, I = Ideal.span (Set.range g) := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let e := (Fintype.equivFin (↥s)).symm
  refine ⟨_, fun j => (e j).val, ?_⟩
  rw [← hs]
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨j,hj⟩ := e.surjective ⟨x,h⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  · rintro ⟨j,rfl⟩
    exact (e j).property

end OMA.Multi

open OMA.Multi in
set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_486107.main := by
  classical
  intro A _ _ _ n J h
  choose r g hg using fun i => finite_generators (J i)
  let I := J 0
  have hs := component_span g J hg
  let w (a : Exp r) := (Module.length A (A ⧸ coeff g I J a)).toNat
  have hfin (a : Exp r) : Module.length A (A ⧸ coeff g I J a) ≠ ⊤ := by
    exact ne_of_lt ((quotient_length_mono (coeff_ge g I J hs a)).trans_lt (lt_top_iff_ne_top.mpr (local_length I h)))
  have hw : Antitone w := fun a b hab => ENat.toNat_le_toNat
    (quotient_length_mono (coeff_inc g I J hs hab)) (hfin a)
  obtain ⟨T,hT⟩ := truncate w hw
  obtain ⟨P,B,hP⟩ := weighted_poly w T hT
  refine ⟨P,B,fun u hu => ?_⟩
  letI := Fintype.ofFinite (Fiber r u)
  refine ⟨∑ a : Fiber r u, w a.val, ?_, ?_⟩
  · rw [length_fiber g I J hs u, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun a _ => (ENat.natCast_toNat_eq_self.mpr (hfin a.val)).symm)
  · rw [hP u hu, Nat.cast_sum]