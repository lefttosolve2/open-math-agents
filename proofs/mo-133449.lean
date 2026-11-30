import OMAStatements.S_mo_133449

namespace PermutationDescent

open Equiv Equiv.Perm OMA.S_mo_133449 BigOperators

variable {α : Type}

lemma sameCycle_stays {σ : Perm α} {s : Finset α} (h : ∀ x, σ x ∈ s ↔ x ∈ s)
    {a x : α} (ha : a ∈ s) (hx : σ.SameCycle a x) : x ∈ s := by
  obtain ⟨i, hi⟩ := hx
  rw [← hi, ← subtypePerm_apply_zpow_of_mem h ha]
  exact ((σ.subtypePerm h ^ i) ⟨a, ha⟩).2

variable [Fintype α]

lemma mem_orbit {σ : Perm α} {a x : α} : x ∈ orbit σ a ↔ σ.SameCycle a x := by
  classical
  simp [orbit]

lemma orbit_mem (σ : Perm α) (a : α) : a ∈ orbit σ a := mem_orbit.mpr SameCycle.rfl

lemma orbit_stable (σ : Perm α) (a : α) (x : α) : σ x ∈ orbit σ a ↔ x ∈ orbit σ a := by
  rw [mem_orbit, mem_orbit, sameCycle_apply_right]

lemma compl_stable [DecidableEq α] {σ : Perm α} {s : Finset α} (h : ∀ x, σ x ∈ s ↔ x ∈ s) (x : α) :
    σ x ∈ sᶜ ↔ x ∈ sᶜ := by
  simp only [Finset.mem_compl, h]

lemma max_exists [LinearOrder α] (h : 0 < Fintype.card α) : ∃ a : α, ∀ x, x ≤ a := by
  classical
  have hu : (Finset.univ : Finset α).Nonempty := Finset.card_pos.mp (by simpa using h)
  exact ⟨Finset.univ.max' hu, fun x => Finset.le_max' _ x (Finset.mem_univ _)⟩

lemma orbit_eq_of_mem {σ : Perm α} {a x : α} (h : x ∈ orbit σ a) :
    orbit σ x = orbit σ a := by
  ext y
  simp only [mem_orbit]
  exact ⟨(mem_orbit.mp h).trans, (mem_orbit.mp h).symm.trans⟩

lemma orbit_of_subtype {σ : Perm α} {s : Finset α} (h : ∀ x, σ x ∈ s ↔ x ∈ s) (x : s) :
    (orbit (σ.subtypePerm h) x).map ⟨Subtype.val, Subtype.val_injective⟩ = orbit σ x.1 := by
  ext y
  simp only [Finset.mem_map, mem_orbit, sameCycle_subtypePerm, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨⟨y, sameCycle_stays h x.2 hy⟩, hy, rfl⟩

lemma cycleCount_split [LinearOrder α] (σ : Perm α) (a : α) :
    cycleCount σ = 1 + cycleCount (σ.subtypePerm (compl_stable (orbit_stable σ a))) := by
  classical
  let s := orbit σ a
  let h := compl_stable (orbit_stable σ a)
  let τ := σ.subtypePerm h
  let liftSet : Finset (↑(sᶜ : Finset α)) ↪ Finset α :=
    ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩
  let fromRest := (Finset.univ.image (orbit τ)).map liftSet
  have hsets : Finset.univ.image (orbit σ) = insert s fromRest := by
    ext t
    simp only [fromRest, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ s
      · exact Or.inl (orbit_eq_of_mem hx)
      · let y : (↑(sᶜ : Finset α)) := ⟨x, Finset.mem_compl.mpr hx⟩
        exact Or.inr ⟨orbit τ y, ⟨y, rfl⟩,
          orbit_of_subtype h y⟩
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨a, rfl⟩
      · obtain ⟨y, rfl⟩ := hw
        exact ⟨y.1, (orbit_of_subtype h y).symm⟩
  have hnot : s ∉ fromRest := by
    rintro hmem
    obtain ⟨t, _, hts⟩ := Finset.mem_map.mp hmem
    have ha : a ∈ liftSet t := hts.symm ▸ orbit_mem σ a
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp ha
    have hya : y.val = a := hy
    exact (Finset.mem_compl.mp y.2) (hya ▸ orbit_mem σ a : y.val ∈ s)
  unfold cycleCount
  rw [hsets, Finset.card_insert_of_notMem hnot]
  simp [fromRest, τ, Nat.add_comm]

lemma follows_properties (ds : List ℕ) :
    ∀ {α : Type} [Fintype α] [LinearOrder α] (σ : Perm α), follows ds α σ →
      (∀ d ∈ ds, 0 < d) ∧ ds.sum = Fintype.card α ∧ ds.length = cycleCount σ := by
  induction ds with
  | nil =>
    intro α _ _ σ h
    have he : IsEmpty α := by simpa only [follows] using h
    let := he
    simp [cycleCount]
  | cons d ds ih =>
    intro α _ _ σ hm
    rw [follows] at hm
    obtain ⟨a, _, s, rfl, hs, h, hm⟩ := hm
    obtain ⟨hp, hsum, hlen⟩ := ih _ hm
    have hc : Fintype.card (↑((orbit σ a)ᶜ : Finset α)) =
        Fintype.card α - (orbit σ a).card := by
      rw [Fintype.card_coe, Finset.card_compl]
    have hpos : 0 < (orbit σ a).card := Finset.card_pos.mpr ⟨a, orbit_mem σ a⟩
    constructor
    · intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hmem
      · exact hs ▸ hpos
      · exact hp d' hmem
    · constructor
      · rw [List.sum_cons, hsum, hc, ← hs]
        exact Nat.add_sub_of_le (Finset.card_le_univ _)
      · rw [List.length_cons, hlen, cycleCount_split σ a]
        exact Nat.add_comm _ _

lemma follows_unique (ds : List ℕ) :
    ∀ (es : List ℕ) {α : Type} [Fintype α] [LinearOrder α] (σ : Perm α),
      follows ds α σ → follows es α σ → ds = es := by
  induction ds with
  | nil =>
    intro es α _ _ σ ha hb
    have he : IsEmpty α := by simpa only [follows] using ha
    cases es with
    | nil => rfl
    | cons d es =>
      rw [follows] at hb
      exact (he.false hb.choose).elim
  | cons d ds ih =>
    intro es α _ _ σ ha hb
    rw [follows] at ha
    obtain ⟨a, hmax, s, rfl, rfl, ha', ha⟩ := ha
    cases es with
    | nil =>
      have he : IsEmpty α := by simpa only [follows] using hb
      exact (he.false a).elim
    | cons e es =>
      rw [follows] at hb
      obtain ⟨b, hmax', t, rfl, rfl, hb', hb⟩ := hb
      have hab : b = a := le_antisymm (hmax b) (hmax' a)
      subst b
      rw [ih es _ ha hb]

lemma follows_exists (m : ℕ) :
    ∀ {α : Type} [Fintype α] [LinearOrder α] (σ : Perm α),
      Fintype.card α = m → ∃ ds, follows ds α σ := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro α _ _ σ hm
    by_cases hz : m = 0
    · exact ⟨[], by rw [follows]; exact Fintype.card_eq_zero_iff.mp (hm.trans hz)⟩
    have hpos : 0 < Fintype.card α := by omega
    obtain ⟨a, ha⟩ := max_exists hpos
    let s := orbit σ a
    let h := compl_stable (orbit_stable σ a)
    have hc : Fintype.card (↑(sᶜ : Finset α)) < m := by
      rw [Fintype.card_coe, Finset.card_compl, hm]
      have hsp : 0 < s.card := Finset.card_pos.mpr ⟨a, orbit_mem σ a⟩
      omega
    obtain ⟨ds, hds⟩ := ih _ hc (σ.subtypePerm h) rfl
    exact ⟨s.card :: ds, by rw [follows]; exact ⟨a, ha, s, rfl, rfl, h, hds⟩⟩

variable [LinearOrder α]

noncomputable def glue (s : Finset α) (c : Perm s) (τ : Perm (↑(sᶜ : Finset α))) : Perm α :=
  c.ofSubtype * τ.ofSubtype

lemma glue_mem {s : Finset α} (c : Perm s) (τ : Perm (↑(sᶜ : Finset α)))
    {x : α} (hx : x ∈ s) : glue s c τ x = (c ⟨x, hx⟩).val := by
  rw [glue, mul_apply, ofSubtype_apply_of_not_mem τ (by simpa using hx),
    ofSubtype_apply_of_mem c hx]

lemma glue_compl {s : Finset α} (c : Perm s) (τ : Perm (↑(sᶜ : Finset α)))
    {x : α} (hx : x ∈ sᶜ) : glue s c τ x = (τ ⟨x, hx⟩).val := by
  rw [glue, mul_apply, ofSubtype_apply_of_mem τ hx]
  exact ofSubtype_apply_of_not_mem c (Finset.mem_compl.mp (τ ⟨x, hx⟩).2)

lemma glue_stable (s : Finset α) (c : Perm s) (τ : Perm (↑(sᶜ : Finset α))) (x : α) :
    glue s c τ x ∈ s ↔ x ∈ s := by
  by_cases hx : x ∈ s
  · rw [glue_mem c τ hx]
    simp [hx, (c ⟨x, hx⟩).2]
  · let hx' : x ∈ sᶜ := Finset.mem_compl.mpr hx
    rw [glue_compl c τ hx']
    simp [hx, Finset.mem_compl.mp (τ ⟨x, hx'⟩).2]

lemma split_left (s : Finset α) (c : Perm s) (τ : Perm (↑(sᶜ : Finset α))) :
    (glue s c τ).subtypePerm (glue_stable s c τ) = c := by
  apply Equiv.ext
  intro x
  exact Subtype.ext (glue_mem c τ x.2)

lemma split_right (s : Finset α) (c : Perm s) (τ : Perm (↑(sᶜ : Finset α))) :
    (glue s c τ).subtypePerm (compl_stable (glue_stable s c τ)) = τ := by
  apply Equiv.ext
  intro x
  exact Subtype.ext (glue_compl c τ x.2)

lemma orbit_glue {s : Finset α} (c : Perm s) (τ : Perm (↑(sᶜ : Finset α)))
    {a : α} (ha : a ∈ s) (hc : ∀ x : s, c.SameCycle ⟨a, ha⟩ x) :
    orbit (glue s c τ) a = s := by
  ext x
  rw [mem_orbit]
  refine ⟨sameCycle_stays (glue_stable s c τ) ha, fun hx => ?_⟩
  have h := hc ⟨x, hx⟩
  rw [← split_left s c τ] at h
  exact sameCycle_subtypePerm.mp h

lemma size_fiber (a : α) (d : ℕ) (ds : List ℕ) (ha : ∀ x, x ≤ a) :
    Nonempty ({σ : Perm α // follows (d :: ds) α σ} ≃
      (Σ s : {s : Finset α // a ∈ s ∧ s.card = d},
        {c : Perm s.1 // ∀ x, c.SameCycle ⟨a, s.2.1⟩ x} ×
        {τ : Perm (↑(s.1ᶜ : Finset α)) // follows ds (↑(s.1ᶜ : Finset α)) τ})) := by
  classical
  let S := {s : Finset α // a ∈ s ∧ s.card = d}
  let H (s : S) := {c : Perm s.1 // ∀ x, c.SameCycle ⟨a, s.2.1⟩ x} ×
      {τ : Perm (↑(s.1ᶜ : Finset α)) // follows ds (↑(s.1ᶜ : Finset α)) τ}
  let F : (Σ s : S, H s) → {σ : Perm α // follows (d :: ds) α σ} := fun ⟨s, c, τ⟩ =>
    ⟨glue s.1 c.1 τ.1, by
      rw [follows]
      refine ⟨a, ha, s.1, (orbit_glue _ _ s.2.1 c.2).symm, s.2.2,
        compl_stable (glue_stable s.1 c.1 τ.1), ?_⟩
      rw [split_right]
      exact τ.2⟩
  have hF : Function.Injective F := by
    rintro ⟨s, c, τ⟩ ⟨t, b, η⟩ h
    have hg : glue s.1 c.1 τ.1 = glue t.1 b.1 η.1 := congrArg Subtype.val h
    have hst : s = t := Subtype.ext <| by
      rw [← orbit_glue c.1 τ.1 s.2.1 c.2, hg, orbit_glue b.1 η.1 t.2.1 b.2]
    subst t
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      ext x
      exact (glue_mem c.1 τ.1 x.2).symm.trans
        ((congrArg (fun σ : Perm α => σ x.val) hg).trans (glue_mem b.1 η.1 x.2))
    · apply Subtype.ext
      ext x
      exact (glue_compl c.1 τ.1 x.2).symm.trans
        ((congrArg (fun σ : Perm α => σ x.val) hg).trans (glue_compl b.1 η.1 x.2))
  have hsurj : Function.Surjective F := by
    rintro ⟨σ, hσ⟩
    rw [follows] at hσ
    obtain ⟨b, hb, s, hs, hsd, h, hm⟩ := hσ
    have hab : b = a := le_antisymm (ha b) (hb a)
    subst b
    have has : a ∈ s := hs.symm ▸ orbit_mem σ a
    have h' : ∀ x, σ x ∈ s ↔ x ∈ s := hs.symm ▸ orbit_stable σ a
    let c := σ.subtypePerm h'
    let τ := σ.subtypePerm h
    have hc (x : s) : c.SameCycle ⟨a, has⟩ x :=
      sameCycle_subtypePerm.mpr (mem_orbit.mp (hs ▸ x.2))
    refine ⟨⟨⟨s, has, hsd⟩, ⟨c, hc⟩, ⟨τ, hm⟩⟩, Subtype.ext ?_⟩
    change glue s c τ = σ
    ext x
    by_cases hx : x ∈ s
    · rw [glue_mem c τ hx]
      rfl
    · rw [glue_compl c τ (Finset.mem_compl.mpr hx)]
      rfl
  exact ⟨(Equiv.ofBijective F ⟨hF, hsurj⟩).symm⟩

lemma card_fullCycles (a : α) : Nat.card {c : Perm α // ∀ x, c.SameCycle a x} =
    (Fintype.card α - 1).factorial := by
  classical
  have hp : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  by_cases ht : 2 ≤ Fintype.card α
  · have hiff (c : Perm α) : (∀ x, c.SameCycle a x) ↔ c.cycleType = {Fintype.card α} := by
      constructor
      · intro h
        have hnf : ∀ x, c x ≠ x := by
          intro x hx
          have hall (y : α) : y = x := ((h y).symm.trans (h x)).eq_of_right hx
          have hsub : Subsingleton α := ⟨fun y z => (hall y).trans (hall z).symm⟩
          have hcard := Fintype.card_le_one_iff_subsingleton.mpr hsub
          omega
        have hcycle : c.IsCycle := ⟨a, hnf a, fun _ _ => h _⟩
        have hs : c.support = Finset.univ := by
          ext x
          simp [mem_support, hnf]
        rw [hcycle.cycleType, hs, Finset.card_univ]
      · intro h x
        have hcycle : c.IsCycle := card_cycleType_eq_one.mp (by simp [h])
        have hs : c.support = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [← sum_cycleType, h]
          simp
        exact hcycle.sameCycle (mem_support.mp (hs ▸ Finset.mem_univ _))
          (mem_support.mp (hs ▸ Finset.mem_univ _))
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card,
      Fintype.card_subtype, card_of_cycleType_singleton ht le_rfl, Nat.choose_self, mul_one]
  · have hcard : Fintype.card α = 1 := by omega
    have hs : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    have he : Nonempty {c : Perm α // ∀ x, c.SameCycle a x} :=
      ⟨⟨1, fun x => (Subsingleton.elim a x) ▸ SameCycle.rfl⟩⟩
    let := hs
    let := he
    rw [Nat.card_unique, hcard]
    rfl

lemma card_sets (a : α) {d : ℕ} (hd : 0 < d) :
    Fintype.card {s : Finset α // a ∈ s ∧ s.card = d} =
      Nat.choose (Fintype.card α - 1) (d - 1) := by
  classical
  let P := ((Finset.univ : Finset α).powersetCard d).filter ({a} ⊆ ·)
  have hquiv : {s : Finset α // a ∈ s ∧ s.card = d} ≃ P := Equiv.subtypeEquivRight fun s => by
    simp [P, and_comm]
  rw [Fintype.card_congr hquiv, Fintype.card_coe]
  simpa [P] using Finset.card_filter_powersetCard_subset ({a} : Finset α) Finset.univ d
    (Finset.subset_univ _) (by simpa using (Nat.succ_le_of_lt hd))

lemma path_count (ds : List ℕ) :
    ∀ {α : Type} [Fintype α] [LinearOrder α] (n : ℕ), Fintype.card α = n →
      (∀ d ∈ ds, 0 < d) → ds.sum = n →
      (Nat.card {σ : Perm α // follows ds α σ} : ℚ) / n.factorial = pathProb n ds := by
  classical
  induction ds with
  | nil =>
    intro α _ _ n hn _ hsum
    have hz : n = 0 := hsum.symm
    let : IsEmpty α := Fintype.card_eq_zero_iff.mp (hn.trans hz)
    have he : Nonempty {σ : Perm α // follows [] α σ} := ⟨⟨1, by rw [follows]; infer_instance⟩⟩
    let := he
    rw [Nat.card_unique, hz]
    norm_num [pathProb]
  | cons d ds ih =>
    intro α _ _ n hn hp hsum
    have hd : 0 < d := hp d List.mem_cons_self
    have hdn : d ≤ n := by simp only [List.sum_cons] at hsum; omega
    have hpos : 0 < n := hd.trans_le hdn
    obtain ⟨a, ha⟩ := max_exists (hn.symm ▸ hpos : 0 < Fintype.card α)
    obtain ⟨E⟩ := size_fiber a d ds ha
    rw [Nat.card_congr E, Nat.card_sigma, pathProb]
    have hdsum : ds.sum = n - d := by simp only [List.sum_cons] at hsum; omega
    have hval (s : {s : Finset α // a ∈ s ∧ s.card = d}) :
        ((Nat.card ({c : Perm s.1 // ∀ x, c.SameCycle ⟨a, s.2.1⟩ x} ×
          {τ : Perm (↑(s.1ᶜ : Finset α)) // follows ds (↑(s.1ᶜ : Finset α)) τ})) : ℚ) =
          (d - 1).factorial * ((n - d).factorial * pathProb (n - d) ds) := by
      have hcs : Fintype.card (↑(s.1ᶜ : Finset α)) = n - d := by
        rw [Fintype.card_coe, Finset.card_compl, hn, s.2.2]
      have hh := ih (α := ↑(s.1ᶜ : Finset α)) (n - d) hcs
        (fun k hk => hp k (List.mem_cons_of_mem _ hk)) hdsum
      have hf : (((n - d).factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have he := (div_eq_iff hf).mp hh
      rw [Nat.card_prod, Nat.cast_mul, card_fullCycles (α := ↑s.1) ⟨a, s.2.1⟩, Fintype.card_coe,
        s.2.2, he, mul_comm (pathProb _ _)]
    have hfac := Nat.choose_mul_factorial_mul_factorial (n := n - 1) (k := d - 1) (by omega)
    have hsub : n - 1 - (d - 1) = n - d := by omega
    rw [hsub] at hfac
    have hrec : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred hpos.ne').symm
    push_cast
    simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_sets a hd, hn]
    have hfac' : ((n - 1).choose (d - 1) : ℚ) * ((d - 1).factorial : ℚ) *
        ((n - d).factorial : ℚ) = ((n - 1).factorial : ℚ) := by exact_mod_cast hfac
    rw [hrec]
    push_cast
    rw [← mul_assoc, ← mul_assoc, hfac']
    field_simp [show (n : ℚ) ≠ 0 by exact_mod_cast hpos.ne',
      show ((n - 1).factorial : ℚ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _]

end PermutationDescent

open OMA.S_mo_133449 PermutationDescent

theorem OMA.solution : type_of% @OMA.S_mo_133449.main := by
  constructor
  · intro n σ
    obtain ⟨ds, hds⟩ := follows_exists n σ (Fintype.card_fin _)
    obtain ⟨hp, hs, hl⟩ := follows_properties ds σ hds
    exact ⟨ds, ⟨hp, hs.trans (Fintype.card_fin _), hl, hds⟩,
      fun es he => follows_unique es ds σ he.2.2.2 hds⟩
  · intro n ds hs hd
    exact path_count (α := Fin n) ds n (Fintype.card_fin _) hs hd
