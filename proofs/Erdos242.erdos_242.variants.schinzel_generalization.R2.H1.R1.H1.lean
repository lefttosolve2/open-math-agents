import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1

-- Step Erdos242.erdos_242.variants.schinzel_generalization.R2.H1.R1.H1, concentration of the prime factors of a shifted integer.
-- Credit: @0thomas

/-!
For the set S of residues of divisors, take the stabilizer H in the
unit group. A multiplier outside H must enlarge every partial set of
subset products saturated by H. The gain is at least a full coset.
The argument below uses elementary finite sets of natural residues.
-/

open Finset
namespace DivisorStabilizer

def units (t : ℕ) := (range t).filter fun a => t.Coprime a

def act (t a b : ℕ) := a*b%t

def shift (t a : ℕ) (S : Finset ℕ) := S.image (act t a)

def stable (t a : ℕ) (S : Finset ℕ) : Prop := ∀ b ∈ S, act t a b ∈ S

def stabilizer (t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (units t).filter fun a => shift t a S ⊆ S

lemma unit_mem {a t : ℕ} : a ∈ units t ↔ a < t ∧ t.Coprime a := by
  simp [units]

lemma mod_unit {a t : ℕ} (ht : 0 < t) (ha : t.Coprime a) : a%t ∈ units t := by
  refine unit_mem.mpr ⟨Nat.mod_lt _ ht,?_⟩
  rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
  exact ha

lemma act_comm (t a b : ℕ) : act t a b = act t b a := by rw [act,act,mul_comm]

lemma act_assoc (t a b c : ℕ) :
    act t (act t a b) c = act t a (act t b c) := by
  simp only [act,Nat.mod_mul_mod,Nat.mul_mod_mod,mul_assoc]

lemma act_swap (t a b c : ℕ) :
    act t a (act t b c) = act t b (act t a c) := by
  rw [← act_assoc,act_comm t a b,act_assoc]

lemma act_one {a t : ℕ} (ha : a ∈ units t) : act t 1 a = a := by
  rw [act,one_mul,Nat.mod_eq_of_lt (unit_mem.mp ha).1]

lemma act_unit {a b t : ℕ} (ha : t.Coprime a) (hb : b ∈ units t) :
    act t a b ∈ units t :=
  mod_unit (Nat.zero_lt_of_lt (unit_mem.mp hb).1) (ha.mul_right (unit_mem.mp hb).2)

lemma act_cancel {t a x y : ℕ} (ha : t.Coprime a)
    (hx : x ∈ units t) (hy : y ∈ units t) (h : act t a x = act t a y) : x = y :=
  (Nat.ModEq.cancel_left_of_coprime ha (show a*x ≡ a*y [MOD t] from h)).eq_of_lt_of_lt
    (unit_mem.mp hx).1 (unit_mem.mp hy).1

lemma shift_mem {t a x : ℕ} {S : Finset ℕ} :
    x ∈ shift t a S ↔ ∃ b ∈ S, act t a b = x := Finset.mem_image

lemma shift_unit {t a : ℕ} {S : Finset ℕ} (ha : t.Coprime a) (hs : S ⊆ units t) :
    shift t a S ⊆ units t := by
  intro x hx
  obtain ⟨b,hb,rfl⟩ := shift_mem.mp hx
  exact act_unit ha (hs hb)

lemma shift_card {t a : ℕ} {S : Finset ℕ} (ha : t.Coprime a) (hs : S ⊆ units t) :
    (shift t a S).card = S.card :=
  Finset.card_image_of_injOn fun _ hx _ hy he => act_cancel ha (hs hx) (hs hy) he

lemma stable_iff {t a : ℕ} {S : Finset ℕ} : stable t a S ↔ shift t a S ⊆ S := by
  constructor
  · intro h x hx
    obtain ⟨b,hb,rfl⟩ := shift_mem.mp hx
    exact h b hb
  · exact fun h x hx => h (shift_mem.mpr ⟨x,hx,rfl⟩)

lemma stab_mem {t a : ℕ} {S : Finset ℕ} :
    a ∈ stabilizer t S ↔ a ∈ units t ∧ stable t a S := by
  rw [stabilizer,mem_filter,stable_iff]

lemma stab_mod {t a : ℕ} {S : Finset ℕ} (ht : 0 < t) (ha : t.Coprime a) :
    a%t ∈ stabilizer t S ↔ stable t a S := by
  rw [stab_mem,and_iff_right (mod_unit ht ha)]
  simp only [stable,act,Nat.mod_mul_mod]

lemma stab_one {t : ℕ} {S : Finset ℕ} (ht : 1 < t) (hs : S ⊆ units t) :
    1 ∈ stabilizer t S := by
  refine stab_mem.mpr ⟨unit_mem.mpr ⟨ht,Nat.coprime_one_right _⟩,?_⟩
  intro b hb
  rw [act_one (hs hb)]
  exact hb

lemma stab_mul {t a b : ℕ} {S : Finset ℕ}
    (ha : a ∈ stabilizer t S) (hb : b ∈ stabilizer t S) :
    act t a b ∈ stabilizer t S := by
  obtain ⟨ha',h1⟩ := stab_mem.mp ha
  obtain ⟨hb',h2⟩ := stab_mem.mp hb
  refine stab_mem.mpr ⟨act_unit (unit_mem.mp ha').2 hb',?_⟩
  intro c hc
  rw [act_assoc]
  exact h1 _ (h2 c hc)

lemma stable_outside {t a x : ℕ} {S : Finset ℕ} (ha : t.Coprime a)
    (hs : S ⊆ units t) (hst : stable t a S) (hx : x ∈ units t) (hn : x ∉ S) :
    act t a x ∉ S := by
  have he : shift t a S = S := Finset.eq_of_subset_of_card_le
    (stable_iff.mp hst) (shift_card ha hs).ge
  intro h
  rw [← he] at h
  obtain ⟨b,hb,hbx⟩ := shift_mem.mp h
  exact hn ((act_cancel ha (hs hb) hx hbx) ▸ hb)

/-- An element which leaves a stable set displaces at least |H| elements. -/
lemma coset_gain {t a : ℕ} {S H : Finset ℕ} (hs : S ⊆ units t) (hh : H ⊆ units t)
    (hst : ∀ h ∈ H, stable t h S) (ha : t.Coprime a) (hn : ¬ stable t a S) :
    S.card + H.card ≤ (S ∪ shift t a S).card := by
  obtain ⟨z,hz,hout⟩ := Finset.not_subset.mp (mt stable_iff.mpr hn)
  have hz' := shift_unit ha hs hz
  have hc := (unit_mem.mp hz').2
  have hdis : Disjoint S (shift t z H) := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨h,hh',rfl⟩ := shift_mem.mp hu
    rw [act_comm] at hx
    exact stable_outside (unit_mem.mp (hh hh')).2 hs (hst h hh') hz' hout hx
  have hsub : shift t z H ⊆ shift t a S := by
    intro u hu
    obtain ⟨h,hh',rfl⟩ := shift_mem.mp hu
    obtain ⟨y,hy,rfl⟩ := shift_mem.mp hz
    exact shift_mem.mpr ⟨act t h y,hst h hh' _ hy,by rw [act_comm t _ h,act_swap]⟩
  have hle := card_le_card (Finset.union_subset_union (Subset.refl S) hsub)
  rw [card_union_of_disjoint hdis,shift_card hc hh] at hle
  exact hle

end DivisorStabilizer

open Finset
namespace DivisorStabilizer

def expand (t : ℕ) (H : Finset ℕ) : List ℕ → Finset ℕ
  | [] => H
  | a :: L => expand t H L ∪ shift t a (expand t H L)

lemma stable_step {t a h : ℕ} {S : Finset ℕ} (hs : stable t h S) :
    stable t h (S ∪ shift t a S) := by
  intro u hu
  rcases mem_union.mp hu with hm | hm
  · exact mem_union_left _ (hs u hm)
  · obtain ⟨b,hb,rfl⟩ := shift_mem.mp hm
    exact mem_union_right _ (shift_mem.mpr ⟨act t h b,hs b hb,act_swap t a h b⟩)

lemma stable_expand {t h : ℕ} {H : Finset ℕ} (hs : stable t h H) (L : List ℕ) :
    stable t h (expand t H L) := by
  induction L with
  | nil => exact hs
  | cons a L ih => rw [expand]; exact stable_step ih

lemma expand_units {t : ℕ} {H : Finset ℕ} (hh : H ⊆ units t)
    {L : List ℕ} (hl : t.Coprime L.prod) : expand t H L ⊆ units t := by
  induction L with
  | nil => exact hh
  | cons a L ih =>
    rw [List.prod_cons,Nat.coprime_mul_iff_right] at hl
    rw [expand]
    exact union_subset (ih hl.2) (shift_unit hl.1 (ih hl.2))

lemma expand_mem {t : ℕ} {H : Finset ℕ} {x : ℕ} (hx : x ∈ H) (L : List ℕ) :
    x ∈ expand t H L := by
  induction L with
  | nil => exact hx
  | cons a L ih => rw [expand]; exact mem_union_left _ ih

lemma expand_mono {t : ℕ} {H K : Finset ℕ} (hh : H ⊆ K) (L : List ℕ) :
    expand t H L ⊆ expand t K L := by
  induction L with
  | nil => exact hh
  | cons a L ih =>
    rw [expand,expand]
    exact Finset.union_subset_union ih (Finset.image_mono _ ih)

lemma expand_divisor {t : ℕ} (ht : 1 < t) (L : List ℕ) :
    ∀ x ∈ expand t {1} L, ∃ d : ℕ, d ∣ L.prod ∧ d%t = x := by
  induction L with
  | nil =>
    intro x hx
    have he : x = 1 := by simpa [expand] using hx
    exact ⟨1,one_dvd _,(Nat.mod_eq_of_lt ht).trans he.symm⟩
  | cons a L ih =>
    intro x hx
    rw [expand] at hx
    rw [List.prod_cons]
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨d,hd,he⟩ := ih x hx
      exact ⟨d,dvd_mul_of_dvd_right hd a,he⟩
    · obtain ⟨u,hu,rfl⟩ := shift_mem.mp hx
      obtain ⟨d,hd,he⟩ := ih u hu
      exact ⟨a*d,Nat.mul_dvd_mul_left a hd,by rw [act,← he,Nat.mul_mod_mod]⟩

lemma expand_transfer {t : ℕ} {H : Finset ℕ} (hh : H ⊆ units t) (L : List ℕ) :
    ∀ x ∈ expand t H L, ∃ h ∈ H, ∃ y ∈ expand t {1} L, act t h y = x := by
  induction L with
  | nil =>
    intro x hx
    exact ⟨x,hx,1,mem_singleton_self _,by rw [act_comm,act_one (hh hx)]⟩
  | cons a L ih =>
    intro x hx
    rw [expand] at hx ⊢
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨h,hh',y,hy,rfl⟩ := ih x hx
      exact ⟨h,hh',y,mem_union_left _ hy,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := shift_mem.mp hx
      obtain ⟨h,hh',y,hy,rfl⟩ := ih u hu
      exact ⟨h,hh',act t a y,mem_union_right _ (shift_mem.mpr ⟨y,hy,rfl⟩),act_swap t h a y⟩

lemma expand_self {t : ℕ} (ht : 1 < t) (L : List ℕ) (hl : t.Coprime L.prod) :
    expand t (stabilizer t (expand t {1} L)) L = expand t {1} L := by
  let S := expand t {1} L
  have hs : S ⊆ units t := expand_units (singleton_subset_iff.mpr
    (unit_mem.mpr ⟨ht,Nat.coprime_one_right t⟩)) hl
  have hh : stabilizer t S ⊆ units t := filter_subset _ _
  apply Subset.antisymm
  · intro x hx
    obtain ⟨h,hh',y,hy,rfl⟩ := expand_transfer hh L x hx
    exact (stab_mem.mp hh').2 y hy
  · exact expand_mono (singleton_subset_iff.mpr (stab_one ht hs)) L

lemma expand_bound {t : ℕ} {H : Finset ℕ}
    (hh : H ⊆ units t) (hgen : ∀ h ∈ H, stable t h H)
    (L : List ℕ) (hl : t.Coprime L.prod)
    (hmax : ∀ a : ℕ, t.Coprime a → stable t a (expand t H L) → a%t ∈ H) :
    ((L.filter (fun q => decide (q%t ∉ H))).length+1) * H.card ≤ (expand t H L).card := by
  induction L with
  | nil => simp [expand]
  | cons a L ih =>
    rw [List.prod_cons,Nat.coprime_mul_iff_right] at hl
    rw [expand] at hmax ⊢
    have hb := ih hl.2 fun u hu hv => hmax u hu (stable_step hv)
    by_cases ha : a%t ∈ H
    · simp only [List.filter_cons,decide_eq_true_eq,ha,not_true_eq_false,if_false]
      exact hb.trans (card_le_card subset_union_left)
    · have hnot : ¬ stable t a (expand t H L) := fun h =>
        ha (hmax a hl.1 (stable_step h))
      have hc := coset_gain (expand_units hh hl.2) hh
        (fun h h' => stable_expand (hgen h h') L) hl.1 hnot
      simp only [List.filter_cons,decide_eq_true_eq,ha,not_false_eq_true,if_true,List.length_cons]
      rw [Nat.add_mul _ 1,one_mul]
      exact (Nat.add_le_add_right hb _).trans hc

lemma length_bound {t : ℕ} (ht : 1 < t) (L : List ℕ) (hl : t.Coprime L.prod) :
    let S := expand t {1} L
    let H := stabilizer t S
    ((L.filter (fun q => decide (q%t ∉ H))).length+1) * H.card ≤ S.card := by
  let S := expand t {1} L
  let H := stabilizer t S
  have he : expand t H L = S := expand_self ht L hl
  have hmax : ∀ a : ℕ, t.Coprime a → stable t a (expand t H L) → a%t ∈ H := by
    intro a ha h
    rw [he] at h
    exact (stab_mod (by omega) ha).mpr h
  have hh : H ⊆ units t := filter_subset _ _
  have hgen : ∀ h ∈ H, stable t h H := fun _ h _ h' => stab_mul h h'
  exact (expand_bound hh hgen L hl hmax).trans (congrArg Finset.card he).le

end DivisorStabilizer

open Finset
namespace DivisorStabilizer

lemma negate {t a b : ℕ} (ht : 0 < t) (h : act t (t-1) a = b%t) : t ∣ a+b := by
  have he : (t-1)*a ≡ b [MOD t] := h
  have hh : a+(t-1)*a = t*a := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left a ht
    omega
  exact ((he.add_left a).dvd_iff (dvd_refl t)).mp (by rw [hh]; exact Nat.dvd_mul_right t a)

lemma excluded {t x p : ℕ} {S : Finset ℕ} (ht : 0 < t)
    (hs : ∀ a ∈ S, ∃ d : ℕ, d ∣ x ∧ d%t = a)
    (hn : ∀ u v : ℕ, u ∣ x → v ∣ x → ¬ t ∣ u+v ∧ ¬ t ∣ p*u+v) :
    Disjoint S (shift t (t-1) (S ∪ shift t p S)) := by
  apply Finset.disjoint_left.mpr
  intro b hb h
  obtain ⟨v,hv,rfl⟩ := hs b hb
  obtain ⟨a,ha,he⟩ := shift_mem.mp h
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨u,hu,rfl⟩ := hs a ha
    rw [act,Nat.mul_mod_mod] at he
    exact (hn u v hu hv).1 (negate ht he)
  · obtain ⟨b,hb',rfl⟩ := shift_mem.mp ha
    obtain ⟨u,hu,rfl⟩ := hs b hb'
    rw [act,act,Nat.mul_mod_mod p u t,Nat.mul_mod_mod] at he
    exact (hn u v hu hv).2 (negate ht he)

lemma plus_translate {t p : ℕ} {S : Finset ℕ} (ht : 0 < t)
    (hs : S ⊆ units t) (hp : t.Coprime p) :
    S.card + (if p%t ∈ stabilizer t S then 0 else 1) * (stabilizer t S).card ≤
      (S ∪ shift t p S).card := by
  split
  · rw [zero_mul,add_zero]
    exact card_le_card subset_union_left
  · rename_i h
    rw [one_mul]
    exact coset_gain hs (filter_subset _ _) (fun _ hh => (stab_mem.mp hh).2)
      hp (mt (stab_mod ht hp).mpr h)

lemma separated_bound {t p : ℕ} {S : Finset ℕ} (ht : 1 < t)
    (hs : S ⊆ units t) (hp : t.Coprime p)
    (hdis : Disjoint S (shift t (t-1) (S ∪ shift t p S))) :
    2*S.card + (if p%t ∈ stabilizer t S then 0 else 1) * (stabilizer t S).card ≤
      Nat.totient t := by
  have hu := union_subset hs (shift_unit hp hs)
  have hc : t.Coprime (t-1) :=
    (Nat.coprime_self_sub_right ht.le).mpr (Nat.coprime_one_right t)
  have hcard := card_le_card (union_subset hs (shift_unit hc hu))
  rw [card_union_of_disjoint hdis,shift_card hc hu] at hcard
  have h := plus_translate (by omega) hs hp
  rw [show Nat.totient t = (units t).card by rfl]
  omega

lemma no_negatives {t p : ℕ} {S : Finset ℕ} (hs : 1 ∈ S)
    (hdis : Disjoint S (shift t (t-1) (S ∪ shift t p S))) :
    t-1 ∉ stabilizer t S ∧ (t-1)*p%t ∉ stabilizer t S := by
  have h0 := Finset.disjoint_left.mp hdis
  constructor
  · intro hn
    have h := (stab_mem.mp hn).2 1 hs
    exact h0 h (shift_mem.mpr ⟨1,mem_union_left _ hs,rfl⟩)
  · intro hn
    have h := (stab_mem.mp hn).2 1 hs
    apply h0 h
    exact shift_mem.mpr ⟨act t p 1,mem_union_right _ (shift_mem.mpr ⟨1,hs,rfl⟩),
      (act_assoc t (t-1) p 1).symm⟩

end DivisorStabilizer

open DivisorStabilizer Finset

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1.H1 := by
  intro t x p ht hx htx htp hn
  let L := x.primeFactorsList
  let S := expand t {1} L
  let H := stabilizer t S
  have ht1 : 1 < t := by omega
  have hL : L.prod = x := Nat.prod_primeFactorsList hx.ne'
  have hl : t.Coprime L.prod := by rw [hL]; exact htx
  have hu : S ⊆ units t := expand_units (singleton_subset_iff.mpr
    (unit_mem.mpr ⟨ht1,Nat.coprime_one_right t⟩)) hl
  have hd : ∀ a ∈ S, ∃ d : ℕ, d ∣ x ∧ d%t = a := by
    have hh := expand_divisor ht1 L
    rw [hL] at hh
    exact hh
  have hs : 1 ∈ S := expand_mem (mem_singleton_self _) L
  have hdis := excluded (by omega : 0 < t) hd hn
  obtain ⟨hneg,hnegp⟩ := no_negatives hs hdis
  refine ⟨H,stab_one ht1 hu,fun _ ha => unit_mem.mp (stab_mem.mp ha).1,
    fun _ ha _ hb => stab_mul ha hb,hneg,hnegp,?_⟩
  have hlen := length_bound ht1 L hl
  have htop := separated_bound ht1 hu htp hdis
  rw [add_mul,mul_assoc]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) _).trans htop
