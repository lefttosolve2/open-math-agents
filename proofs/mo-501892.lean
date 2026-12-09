import OMAStatements.S_mo_501892

namespace OMA.S_mo_501892

variable {n : ℕ}

lemma liftBands {G : Type*} [Group G] (f : Fin n → Fin n → G)
    (d : ∀ i, f i i = 1) (s : ∀ i j, f i j = f j i)
    (t : ∀ {i j k}, i < j → j < k → f j k * f i j = f i k * f j k ∧
      f j k * f i j = f i j * f i k)
    (dj : ∀ {i j k l}, i < j → j < k → k < l → f i j * f k l = f k l * f i j)
    (ne : ∀ {i j k l}, i < j → j < k → k < l → f i l * f j k = f j k * f i l) :
    ∃ p : Braid n →* G, ∀ i j, p (band i j) = f i j := by
  have h : ∀ r ∈ relators n, (FreeGroup.lift (fun x : Names n => f x.1 x.2)) r = 1 := by
    intro r hr
    change Rel n r at hr
    cases hr with
    | diag i => simpa [letter] using d i
    | symm i j => simp [letter, s i j]
    | triA h h' => simp [letter, (t h h').1]
    | triB h h' => simp [letter, (t h h').2]
    | disjoint h h' h'' => simp [letter, dj h h' h'']
    | nested h h' h'' => simp [letter, ne h h' h'']
  exact ⟨PresentedGroup.toGroup h, fun i j => PresentedGroup.toGroup.of h⟩

lemma bandRel {w : FreeGroup (Names n)} (h : Rel n w) : PresentedGroup.mk (relators n) w = 1 :=
  PresentedGroup.one_of_mem h

lemma letterMk (i j : Fin n) : PresentedGroup.mk (relators n) (letter i j) = band i j := rfl

lemma bdiag (i : Fin n) : band i i = 1 := bandRel (Rel.diag i)

lemma bsymm (i j : Fin n) : band i j = band j i :=
  mul_inv_eq_one.mp (by simpa only [map_mul, map_inv, letterMk] using bandRel (Rel.symm i j))

lemma btri {i j k : Fin n} (h : i < j) (h' : j < k) :
    band j k * band i j = band i k * band j k ∧ band j k * band i j = band i j * band i k :=
  ⟨mul_inv_eq_one.mp (by simpa only [map_mul, map_inv, letterMk] using bandRel (Rel.triA h h')),
    mul_inv_eq_one.mp (by simpa only [map_mul, map_inv, letterMk] using bandRel (Rel.triB h h'))⟩

lemma bdj {i j k l : Fin n} (h : i < j) (h' : j < k) (h'' : k < l) :
    band i j * band k l = band k l * band i j :=
  mul_inv_eq_one.mp (by simpa only [map_mul, map_inv, letterMk] using bandRel (Rel.disjoint h h' h''))

lemma bne {i j k l : Fin n} (h : i < j) (h' : j < k) (h'' : k < l) :
    band i l * band j k = band j k * band i l :=
  mul_inv_eq_one.mp (by simpa only [map_mul, map_inv, letterMk] using bandRel (Rel.nested h h' h''))

lemma allBands {H : Subgroup (Braid n)} (h : ∀ i j, band i j ∈ H) : ∀ b : Braid n, b ∈ H := by
  intro b
  induction b using PresentedGroup.induction_on with
  | H w =>
    induction w using FreeGroup.induction_on with
    | C1 => simpa only [map_one] using H.one_mem
    | of x => exact h x.1 x.2
    | inv_of x hx => simpa only [map_inv] using H.inv_mem hx
    | mul x y hx hy => simpa only [map_mul] using H.mul_mem hx hy

lemma swapSlide {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (i j : α) :
    p * Equiv.swap i j = Equiv.swap (p i) (p j) * p := by
  simpa using (Equiv.swap_mul_eq_mul_swap p (p i) (p j)).symm

lemma swapTri {i j k : Fin n} (h : i < j) (h' : j < k) :
    Equiv.swap j k * Equiv.swap i j = Equiv.swap i k * Equiv.swap j k ∧
    Equiv.swap j k * Equiv.swap i j = Equiv.swap i j * Equiv.swap i k := by
  constructor
  · simpa [Equiv.swap_apply_of_ne_of_ne h.ne (h.trans h').ne] using swapSlide (Equiv.swap j k) i j
  · symm
    simpa [Equiv.swap_apply_of_ne_of_ne (h.trans h').ne' h'.ne'] using swapSlide (Equiv.swap i j) i k

lemma swapDj {i j k l : Fin n} (h : i < j) (h' : j < k) (h'' : k < l) :
    Equiv.swap i j * Equiv.swap k l = Equiv.swap k l * Equiv.swap i j := by
  simpa [Equiv.swap_apply_of_ne_of_ne (h.trans h').ne' h'.ne', Equiv.swap_apply_of_ne_of_ne (h.trans (h'.trans h'')).ne' (h'.trans h'').ne'] using swapSlide (Equiv.swap i j) k l

lemma swapNe {i j k l : Fin n} (h : i < j) (h' : j < k) (h'' : k < l) :
    Equiv.swap i l * Equiv.swap j k = Equiv.swap j k * Equiv.swap i l := by
  simpa [Equiv.swap_apply_of_ne_of_ne h.ne' (h'.trans h'').ne, Equiv.swap_apply_of_ne_of_ne (h.trans h').ne' h''.ne] using swapSlide (Equiv.swap i l) j k

lemma permExists (n : ℕ) : ∃ p : Braid n →* Equiv.Perm (Fin n), ∀ i j, p (band i j) = Equiv.swap i j := by
  apply liftBands Equiv.swap
  · intro i; ext x; simp
  · exact Equiv.swap_comm
  · exact swapTri
  · exact swapDj
  · exact swapNe

lemma intervalBands (H : Subgroup (Braid n)) (i j : Fin n) (hij : i ≤ j)
    (h : ∀ a b : Fin n, i ≤ a → b ≤ j → a.val + 1 = b.val → band a b ∈ H) : band i j ∈ H := by
  generalize hv : j.val = m
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    rcases eq_or_lt_of_le hij with e | lt
    · subst j; simpa only [bdiag] using H.one_mem
    let b : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hb : b.val + 1 = j.val := by dsimp [b]; omega
    have hl : b < j := by omega
    have hi : i ≤ b := by omega
    by_cases e : i = b
    · exact h i j le_rfl le_rfl (by rwa [e])
    have ib := ih b.val (by omega) b hi (fun a c ha hc => h a c ha (hc.trans hl.le)) rfl
    have bj := h b j hi le_rfl hb
    have rel := (btri (lt_of_le_of_ne hi e) hl).1
    have eq : band i j = band b j * band i b * (band b j)⁻¹ := by rw [rel]; simp
    rw [eq]
    exact H.mul_mem (H.mul_mem bj ib) (H.inv_mem bj)

lemma adjAll (H : Subgroup (Braid n)) (h : ∀ i j : Fin n, i.val + 1 = j.val → band i j ∈ H)
    (b : Braid n) : b ∈ H := by
  apply allBands (H := H) _ b
  intro i j
  rcases le_total i j with le | le
  · exact intervalBands H i j le (fun a b _ _ e => h a b e)
  · rw [bsymm]; exact intervalBands H j i le (fun a b _ _ e => h a b e)

lemma adjSlideOrdered {i j k l : Fin n} (h : i.val + 1 = j.val) (kl : k < l) :
    let a := band i j
    let b := band k l
    let d := band (Equiv.swap i j k) (Equiv.swap i j l)
    a * b = d * a ∨ a * d = b * a := by
  dsimp
  have ij : i < j := by omega
  rcases lt_trichotomy k i with ki | rfl | ik
  · rcases lt_trichotomy l i with li | rfl | il
    · left
      simpa [Equiv.swap_apply_of_ne_of_ne ki.ne (ki.trans ij).ne, Equiv.swap_apply_of_ne_of_ne li.ne (li.trans ij).ne] using (bdj kl li ij).symm
    · left
      simpa [Equiv.swap_apply_of_ne_of_ne ki.ne (ki.trans ij).ne] using (btri ki ij).1
    · have jl : j ≤ l := by omega
      rcases eq_or_lt_of_le jl with rfl | jl
      · right
        simpa [Equiv.swap_apply_of_ne_of_ne ki.ne (ki.trans ij).ne] using (btri ki ij).1
      · left
        simpa [Equiv.swap_apply_of_ne_of_ne ki.ne (ki.trans ij).ne, Equiv.swap_apply_of_ne_of_ne il.ne' jl.ne'] using (bne ki ij jl).symm
  · have jl : j ≤ l := by omega
    rcases eq_or_lt_of_le jl with rfl | jl
    · left; simp [bsymm j k]
    · left
      simpa [Equiv.swap_apply_of_ne_of_ne kl.ne' jl.ne'] using (btri ij jl).2.symm
  · have jk : j ≤ k := by omega
    rcases eq_or_lt_of_le jk with rfl | jk
    · right
      simpa [Equiv.swap_apply_of_ne_of_ne (ij.trans kl).ne' kl.ne'] using (btri ij kl).2.symm
    · left
      simpa [Equiv.swap_apply_of_ne_of_ne ik.ne' jk.ne', Equiv.swap_apply_of_ne_of_ne (ik.trans kl).ne' (jk.trans kl).ne'] using bdj ij jk kl

lemma adjSlide {i j : Fin n} (h : i.val + 1 = j.val) (k l : Fin n) :
    let a := band i j
    let b := band k l
    let d := band (Equiv.swap i j k) (Equiv.swap i j l)
    a * b = d * a ∨ a * d = b * a := by
  rcases lt_trichotomy k l with kl | rfl | lk
  · exact adjSlideOrdered h kl
  · left; simp only [bdiag, mul_one, one_mul]
  · simpa only [bsymm l k, bsymm (Equiv.swap i j l) (Equiv.swap i j k)] using adjSlideOrdered h lk

def Squares (n : ℕ) : Subgroup (Braid n) := Subgroup.closure (Set.range (fun x : Names n => band x.1 x.2 ^ 2))

lemma square_mem (i j : Fin n) : band i j ^ 2 ∈ Squares n := Subgroup.subset_closure ⟨(i,j),rfl⟩

lemma slide_mem {G : Type*} [Group G] (H : Subgroup G) (a b d : G) (ha : a ^ 2 ∈ H) (hd : d ^ 2 ∈ H)
    (h : a * b = d * a ∨ a * d = b * a) :
    a * b ^ 2 * a⁻¹ ∈ H ∧ a⁻¹ * b ^ 2 * a ∈ H := by
  have f : a * b ^ 2 * a⁻¹ = (a * b * a⁻¹)^2 := by simp only [pow_two]; group
  have g : a⁻¹ * b ^ 2 * a = (a⁻¹ * b * a)^2 := by simp only [pow_two]; group
  rcases h with h | h
  · have eq : a * b * a⁻¹ = d := by rw [h]; simp
    have hf : a * b ^ 2 * a⁻¹ ∈ H := by rwa [f, eq]
    refine ⟨hf, ?_⟩
    have e : a⁻¹ * b ^ 2 * a = (a ^ 2)⁻¹ * (a * b ^ 2 * a⁻¹) * a ^ 2 := by group
    rw [e]; exact H.mul_mem (H.mul_mem (H.inv_mem ha) hf) ha
  · have eq : a⁻¹ * b * a = d := by rw [mul_assoc, ← h]; simp
    have hg : a⁻¹ * b ^ 2 * a ∈ H := by rwa [g, eq]
    refine ⟨?_, hg⟩
    have e : a * b ^ 2 * a⁻¹ = a ^ 2 * (a⁻¹ * b ^ 2 * a) * (a ^ 2)⁻¹ := by group
    rw [e]; exact H.mul_mem (H.mul_mem ha hg) (H.inv_mem ha)

lemma normal_if {G : Type*} [Group G] (S : Set G) (a : G)
    (h : ∀ b ∈ S, a * b * a⁻¹ ∈ Subgroup.closure S) :
    ∀ b ∈ Subgroup.closure S, a * b * a⁻¹ ∈ Subgroup.closure S := by
  let H := Subgroup.closure S
  intro b hb
  exact (Subgroup.closure_le (K := H.comap (MulAut.conj a).toMonoidHom)).2 h hb

lemma squaresNormal (n : ℕ) : (Squares n).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  intro b _
  apply adjAll _ _ b
  intro i j h
  let a := band i j
  have ha : ∀ g ∈ Squares n, a * g * a⁻¹ ∈ Squares n := by
    apply normal_if
    rintro _ ⟨⟨k,l⟩,rfl⟩
    exact (slide_mem _ _ _ _ (square_mem i j) (square_mem _ _) (adjSlide h k l)).1
  have hb : ∀ g ∈ Squares n, a⁻¹ * g * (a⁻¹)⁻¹ ∈ Squares n := by
    apply normal_if
    rintro _ ⟨⟨k,l⟩,rfl⟩
    rw [inv_inv]
    exact (slide_mem _ _ _ _ (square_mem i j) (square_mem _ _) (adjSlide h k l)).2
  apply Subgroup.mem_normalizer_iff.mpr
  change ∀ g, g ∈ Squares n ↔ a * g * a⁻¹ ∈ Squares n
  exact fun g => ⟨ha g, fun hg => by simpa [mul_assoc] using hb _ hg⟩

lemma involInv {G : Type*} [Group G] {a : G} (h : a * a = 1) : a⁻¹ = a := by
  calc
    a⁻¹ = a⁻¹ * (a * a) := by rw [h, mul_one]
    _ = a := by group

lemma quotientSlide {G : Type*} [Group G] (p : Braid n →* Equiv.Perm (Fin n)) (q : Braid n →* G)
    (hp : ∀ i j, p (band i j) = Equiv.swap i j) (hq : ∀ i j, q (band i j) * q (band i j) = 1) :
    ∀ b i j, q b * q (band i j) * (q b)⁻¹ = q (band (p b i) (p b j)) := by
  let H : Subgroup (Braid n) := {
    carrier := {b | ∀ i j, q b * q (band i j) * (q b)⁻¹ = q (band (p b i) (p b j))}
    one_mem' := by intro i j; simp
    mul_mem' := by
      intro a b ha hb i j
      change ∀ i j, q a * q (band i j) * (q a)⁻¹ = q (band (p a i) (p a j)) at ha
      change ∀ i j, q b * q (band i j) * (q b)⁻¹ = q (band (p b i) (p b j)) at hb
      simp only [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
      calc
        _ = q a * (q b * q (band i j) * (q b)⁻¹) * (q a)⁻¹ := by group
        _ = _ := by rw [hb, ha]
    inv_mem' := by
      intro a ha i j
      change ∀ i j, q a * q (band i j) * (q a)⁻¹ = q (band (p a i) (p a j)) at ha
      have hh := ha ((p a)⁻¹ i) ((p a)⁻¹ j)
      have ei : p a ((p a)⁻¹ i) = i := by simp
      have ej : p a ((p a)⁻¹ j) = j := by simp
      rw [ei, ej] at hh
      simp only [map_inv, inv_inv]
      simpa [mul_assoc] using (congrArg (fun g => (q a)⁻¹ * g * q a) hh).symm }
  intro b
  have hb := adjAll H (fun i j h k l => by
    rw [hp]
    rcases adjSlide h k l with hh | hh
    · simpa only [map_mul, mul_assoc, mul_inv_cancel, mul_one] using congrArg (fun g => q g * (q (band i j))⁻¹) hh
    · have e := congrArg (fun g => (q (band i j))⁻¹ * q g) hh
      simp only [map_mul, ← mul_assoc, inv_mul_cancel, one_mul] at e
      simpa only [involInv (hq i j)] using e.symm) b
  exact hb

section
variable {α G : Type*} [Group G]

def pairGens (t : α → α → G) (U : Finset α) : Set G :=
  {g | ∃ i ∈ U, ∃ j ∈ U, g = t i j}

lemma pair_mem (t : α → α → G) {U : Finset α} {i j : α} (hi : i ∈ U) (hj : j ∈ U) :
    t i j ∈ Subgroup.closure (pairGens t U) := Subgroup.subset_closure ⟨i,hi,j,hj,rfl⟩

variable [DecidableEq α]

lemma swap_mem' {U : Finset α} {i j y : α} (hi : i ∈ U) (hj : j ∈ U) (hy : y ∈ U) :
    Equiv.swap i j y ∈ U := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

lemma stripStep (t : α → α → G) (td : ∀ x, t x x = 1) (ts : ∀ x y, t x y = t y x)
    (tt : ∀ i j, t i j * t i j = 1)
    (slide : ∀ a b i j, t a b * t i j * t a b = t (Equiv.swap a b i) (Equiv.swap a b j))
    {U : Finset α} {x y i j : α} (hx : x ∈ U) (hy : y ∈ U) (hi : i ∈ U) (hj : j ∈ U) :
    t (Equiv.swap i j y) x * t i j * t y x ∈ Subgroup.closure (pairGens t (U.erase x)) := by
  let H := Subgroup.closure (pairGens t (U.erase x))
  by_cases e : i = j
  · subst j
    simpa only [Equiv.swap_self, Equiv.refl_apply, td, mul_one, tt] using H.one_mem
  have move : ∀ {y z}, y ∈ U → z ∈ U → y ≠ z → t z x * t y z * t y x ∈ H := by
    intro y z hy hz ne
    by_cases a : y = x
    · subst y; rw [ts x z, tt, td, mul_one]; exact H.one_mem
    by_cases b : z = x
    · subst z; rw [td, one_mul, tt]; exact H.one_mem
    have e1 : t z x * t y z = t y x * t z x := by
      have h1 := congrArg (fun v => v * t z x) (slide z x y z)
      simpa only [mul_assoc, tt, mul_one, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ne a] using h1
    rw [e1, slide, Equiv.swap_apply_of_ne_of_ne ne.symm b, Equiv.swap_apply_right]
    exact pair_mem t (Finset.mem_erase.mpr ⟨b,hz⟩) (Finset.mem_erase.mpr ⟨a,hy⟩)
  by_cases a : y = i
  · subst i; rw [Equiv.swap_apply_left]; exact move hy hj e
  by_cases b : y = j
  · subst j; rw [Equiv.swap_apply_right, ts i y]; exact move hy hi (Ne.symm e)
  rw [Equiv.swap_apply_of_ne_of_ne a b, slide]
  have nox : ∀ u, u ≠ y → Equiv.swap y x u ≠ x := by
    intro u hu hu'
    exact hu ((Equiv.swap y x).injective (hu'.trans (Equiv.swap_apply_left y x).symm))
  exact pair_mem t (Finset.mem_erase.mpr ⟨nox i (Ne.symm a), swap_mem' hy hx hi⟩)
    (Finset.mem_erase.mpr ⟨nox j (Ne.symm b), swap_mem' hy hx hj⟩)

lemma strip (p : G →* Equiv.Perm α) (t : α → α → G)
    (td : ∀ x, t x x = 1) (ts : ∀ x y, t x y = t y x)
    (tt : ∀ i j, t i j * t i j = 1)
    (tp : ∀ i j, p (t i j) = Equiv.swap i j)
    (slide : ∀ a b i j, t a b * t i j * t a b = t (Equiv.swap a b i) (Equiv.swap a b j))
    {U : Finset α} {x : α} (hx : x ∈ U) {g : G} (hg : g ∈ Subgroup.closure (pairGens t U)) :
    p g x ∈ U ∧ t (p g x) x * g ∈ Subgroup.closure (pairGens t (U.erase x)) := by
  let H := Subgroup.closure (pairGens t (U.erase x))
  have step : ∀ i ∈ U, ∀ j ∈ U, ∀ b : G,
      (p b x ∈ U ∧ t (p b x) x * b ∈ H) →
      p (t i j * b) x ∈ U ∧ t (p (t i j * b) x) x * (t i j * b) ∈ H := by
    intro i hi j hj b hb
    simp only [map_mul, Equiv.Perm.mul_apply, tp]
    refine ⟨swap_mem' hi hj hb.1, ?_⟩
    have e : t (Equiv.swap i j (p b x)) x * (t i j * b) =
        (t (Equiv.swap i j (p b x)) x * t i j * t (p b x) x) * (t (p b x) x * b) := by
      simp only [mul_assoc, ← mul_assoc (t (p b x) x), tt, one_mul]
    rw [e]
    exact H.mul_mem (stripStep t td ts tt slide hx hb.1 hi hj) hb.2
  induction hg using Subgroup.closure_induction_left with
  | one => simpa only [map_one, Equiv.Perm.one_apply, td, mul_one] using And.intro hx H.one_mem
  | mul_left a ha b hb ih =>
    obtain ⟨i,hi,j,hj,rfl⟩ := ha
    exact step i hi j hj b ih
  | inv_mul_cancel a ha b hb ih =>
    obtain ⟨i,hi,j,hj,rfl⟩ := ha
    rw [involInv (tt i j)]
    exact step i hi j hj b ih

lemma abstractKernel (p : G →* Equiv.Perm α) (t : α → α → G)
    (td : ∀ x, t x x = 1) (ts : ∀ x y, t x y = t y x)
    (tt : ∀ i j, t i j * t i j = 1)
    (tp : ∀ i j, p (t i j) = Equiv.swap i j)
    (slide : ∀ a b i j, t a b * t i j * t a b = t (Equiv.swap a b i) (Equiv.swap a b j))
    (U : Finset α) : ∀ g ∈ Subgroup.closure (pairGens t U), p g = 1 → g = 1 := by
  induction U using Finset.induction_on with
  | empty =>
    have e : pairGens t (∅ : Finset α) = ∅ := by ext g; simp [pairGens]
    simpa only [e, Subgroup.closure_empty, Subgroup.mem_bot] using fun (g : G) (h : g = 1) (_ : p g = 1) => h
  | insert x V hx ih =>
    intro g hg hp
    have h := (strip p t td ts tt tp slide (Finset.mem_insert_self x V) hg).2
    rw [hp, Equiv.Perm.one_apply, td, one_mul, Finset.erase_insert hx] at h
    exact ih g h hp

end

lemma pureKernel (p : Braid n →* Equiv.Perm (Fin n)) (hp : ∀ i j, p (band i j) = Equiv.swap i j) :
    p.ker ≤ Squares n := by
  letI : (Squares n).Normal := squaresNormal n
  have hk : Squares n ≤ p.ker := by
    apply (Subgroup.closure_le (K := p.ker)).mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    simp [MonoidHom.mem_ker, hp, pow_two]
  let q := QuotientGroup.mk' (Squares n)
  let d := QuotientGroup.lift (Squares n) p hk
  let t := fun i j : Fin n => q (band i j)
  have dq (g : Braid n) : d (q g) = p g := QuotientGroup.lift_mk' _ hk _
  have tt (i j : Fin n) : t i j * t i j = 1 := by
    change q (band i j) * q (band i j) = 1
    rw [← map_mul, ← pow_two]
    exact (QuotientGroup.eq_one_iff _).2 (square_mem i j)
  have ts (a b i j : Fin n) : t a b * t i j * t a b = t (Equiv.swap a b i) (Equiv.swap a b j) := by
    simpa only [t, hp, involInv (tt a b)] using quotientSlide p q hp tt (band a b) i j
  intro g hg
  let H := Subgroup.closure (pairGens t Finset.univ)
  have hq : q g ∈ H := allBands (H := H.comap q) (fun i j => pair_mem t (Finset.mem_univ i) (Finset.mem_univ j)) g
  have he := abstractKernel d t (fun i => by simp [t, bdiag])
    (fun i j => congrArg q (bsymm i j)) tt (fun i j => (dq _).trans (hp i j)) ts Finset.univ (q g) hq
    ((dq g).trans hg)
  exact (QuotientGroup.eq_one_iff g).mp he

def preserves {α β : Type*} (f : α → β) : Subgroup (Equiv.Perm α) where
  carrier := {p | ∀ x, f (p x) = f x}
  one_mem' := by intro x; rfl
  mul_mem' := by intro a b ha hb x; exact (ha (b x)).trans (hb x)
  inv_mem' := by intro p hp x; simpa using (hp (p⁻¹ x)).symm

lemma colorSwap (c : Fin n → ℕ) {i j : Fin n} (h : c i = c j) (x : Fin n) : c (Equiv.swap i j x) = c x := by
  by_cases e : x = i
  · subst x; simpa using h.symm
  by_cases f : x = j
  · subst x; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne e f]

lemma permLift {H : Subgroup (Braid n)} (p : Braid n →* Equiv.Perm (Fin n))
    (hp : ∀ i j, p (band i j) = Equiv.swap i j) (c : Fin n → ℕ)
    (hh : ∀ i j, c i = c j → band i j ∈ H) : ∀ (f : Equiv.Perm (Fin n)),
    (∀ i, c (f i) = c i) → f ∈ H.map p := by
  intro f
  generalize hc : f.support.card = m
  induction m using Nat.strongRecOn generalizing f with
  | ind m ih =>
    intro hf
    by_cases h : f = 1
    · rw [h]; exact (H.map p).one_mem
    have hx : ∃ x, f x ≠ x := by
      by_contra! g
      exact h (Equiv.ext g)
    obtain ⟨x,hx⟩ := hx
    let g := Equiv.swap x (f x) * f
    have hsub : g.support ⊂ f.support := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro y hy
        exact (Equiv.Perm.mem_support_swap_mul_imp_mem_support_ne hy).1
      · intro he
        have hx' : x ∈ f.support := Equiv.Perm.mem_support.mpr hx
        rw [← he] at hx'
        exact (Equiv.Perm.mem_support_swap_mul_imp_mem_support_ne hx').2 rfl
    have hg := ih g.support.card (hc ▸ Finset.card_lt_card hsub) g rfl (fun i =>
      (colorSwap c (hf x).symm (f i)).trans (hf i))
    have hs : Equiv.swap x (f x) ∈ H.map p := ⟨band x (f x), hh _ _ (hf x).symm, hp _ _⟩
    simpa [g] using (H.map p).mul_mem hs hg

lemma sameBands (c : Fin n → ℕ) (hc : Monotone c) :
    ∀ i j, c i = c j → band i j ∈ Subgroup.closure (generators c) := by
  have forward : ∀ i j, i ≤ j → c i = c j → band i j ∈ Subgroup.closure (generators c) := by
    intro i j le eq
    apply intervalBands _ i j le
    intro a b ia bj ab
    have alb : a ≤ b := by omega
    have h := (hc ia).antisymm' ((hc (alb.trans bj)).trans_eq eq.symm)
    have h' := (hc (ia.trans alb)).antisymm' ((hc bj).trans_eq eq.symm)
    exact Subgroup.subset_closure (Or.inl ⟨a,b,ab,h.trans h'.symm,rfl⟩)
  intro i j e
  rcases le_total i j with le | le
  · exact forward i j le e
  · rw [bsymm]; exact forward j i le e.symm

lemma last_exists (c : Fin n → ℕ) (i : Fin n) : ∃ r, c r = c i ∧ Last c r := by
  let s := Finset.univ.filter (fun x => c x = c i)
  have hn : s.Nonempty := ⟨i, by simp [s]⟩
  have he : c (s.max' hn) = c i := (Finset.mem_filter.mp (s.max'_mem hn)).2
  exact ⟨s.max' hn, he, fun a ha => s.le_max' a (by simp [s, ha.trans he])⟩

lemma first_exists (c : Fin n → ℕ) (i : Fin n) : ∃ r, c r = c i ∧ First c r := by
  let s := Finset.univ.filter (fun x => c x = c i)
  have hn : s.Nonempty := ⟨i, by simp [s]⟩
  have he : c (s.min' hn) = c i := (Finset.mem_filter.mp (s.min'_mem hn)).2
  exact ⟨s.min' hn, he, fun a ha => s.min'_le a (by simp [s, ha.trans he])⟩

lemma allSquares (c : Fin n → ℕ) (hc : Monotone c) :
    ∀ i j, band i j ^ 2 ∈ Subgroup.closure (generators c) := by
  let H := Subgroup.closure (generators c)
  have same := sameBands c hc
  suffices h : ∀ i j, i ≤ j → band i j ^ 2 ∈ H by
    intro i j
    rcases le_total i j with le | le
    · exact h i j le
    · rw [bsymm]; exact h j i le
  intro i j le
  by_cases e : c i = c j
  · exact H.pow_mem (same i j e) 2
  have lt : c i < c j := lt_of_le_of_ne (hc le) e
  obtain ⟨r,hr,hr'⟩ := last_exists c i
  obtain ⟨s,hs,hs'⟩ := first_exists c j
  have hcs : c r < c s := by simpa [hr,hs] using lt
  have rs : r < s := lt_of_not_ge (fun h => hcs.not_ge (hc h))
  have ir := hr' i hr.symm
  have sj := hs' j hs.symm
  have sq : band r s ^ 2 ∈ H := Subgroup.subset_closure (Or.inr ⟨r,s,hcs,hr',hs',rfl⟩)
  have step : band i s ^ 2 ∈ H := by
    rcases eq_or_lt_of_le ir with er | er
    · rwa [er]
    have eq : band i s = (band i r)⁻¹ * band r s * band i r := by
      rw [mul_assoc, (btri er rs).2]; simp
    have hm := same i r hr.symm
    rw [eq, show ((band i r)⁻¹ * band r s * band i r)^2 =
      (band i r)⁻¹ * band r s ^ 2 * band i r by simp only [pow_two]; group]
    exact H.mul_mem (H.mul_mem (H.inv_mem hm) sq) hm
  rcases eq_or_lt_of_le sj with es | es
  · rwa [← es]
  have eq : band i j = band s j * band i s * (band s j)⁻¹ := by rw [(btri (ir.trans_lt rs) es).1]; simp
  have hm := same s j hs
  rw [eq, show (band s j * band i s * (band s j)⁻¹)^2 =
    band s j * band i s ^ 2 * (band s j)⁻¹ by simp only [pow_two]; group]
  exact H.mul_mem (H.mul_mem hm step) (H.inv_mem hm)

lemma generation (p : Braid n →* Equiv.Perm (Fin n)) (hp : ∀ i j, p (band i j) = Equiv.swap i j)
    (c : Fin n → ℕ) (hc : Monotone c) (b : Braid n) :
    (∀ i, c (p b i) = c i) ↔ b ∈ Subgroup.closure (generators c) := by
  let H := Subgroup.closure (generators c)
  have hsq : Squares n ≤ H := by
    apply (Subgroup.closure_le (K := H)).mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact allSquares c hc i j
  constructor
  · intro hb
    obtain ⟨g,hg,he⟩ := permLift p hp c (sameBands c hc) (p b) hb
    have hk : g⁻¹ * b ∈ p.ker := by simp [MonoidHom.mem_ker, he]
    have hg' := H.mul_mem hg (hsq (pureKernel p hp hk))
    simpa [mul_assoc] using hg'
  · have hgen : generators c ⊆ (preserves c).comap p := by
      intro g hg
      change ∀ i, c (p g i) = c i
      rcases hg with ⟨i,j,_,e,rfl⟩ | ⟨i,j,_,_,_,rfl⟩
      · rw [hp]; exact colorSwap c e
      · simp [hp,pow_two]
    intro hb
    exact (Subgroup.closure_le (K := (preserves c).comap p)).mpr hgen hb

def ordWeight (i j x y : Fin n) : ℤ :=
  if x = i then (if i < y ∧ y ≤ j then 1 else 0)
  else if x = j then (if i < y ∧ y < j then -1 else 0) else 0

def crossing (i j : Fin n) : Equiv.Perm (ℤ × Fin n × Fin n) where
  toFun v := (v.1 + ordWeight i j v.2.1 v.2.2, Equiv.swap i j v.2.1, Equiv.swap i j v.2.2)
  invFun v := (v.1 - ordWeight i j (Equiv.swap i j v.2.1) (Equiv.swap i j v.2.2), Equiv.swap i j v.2.1, Equiv.swap i j v.2.2)
  left_inv := by rintro ⟨z,x,y⟩; simp
  right_inv := by rintro ⟨z,x,y⟩; simp

def crossBand (i j : Fin n) : Equiv.Perm (ℤ × Fin n × Fin n) :=
  if i ≤ j then crossing i j else crossing j i

lemma cross_sorted {i j : Fin n} (h : i ≤ j) : crossBand i j = crossing i j := if_pos h

lemma cross_diag (i : Fin n) : crossBand i i = 1 := by
  rw [cross_sorted le_rfl]
  ext ⟨z,x,y⟩ <;> simp [crossing, ordWeight, show ¬(i < y ∧ y ≤ i) by omega] <;> omega

lemma cross_symm (i j : Fin n) : crossBand i j = crossBand j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [crossBand, h.le, h.not_ge]
  · rfl
  · simp [crossBand, h.le, h.not_ge]

lemma cross_mul {i j k l : Fin n} (h : i ≤ j) (h' : k ≤ l) (z : ℤ) (x y : Fin n) :
    (crossBand i j * crossBand k l) (z,x,y) =
    (z + ordWeight k l x y + ordWeight i j (Equiv.swap k l x) (Equiv.swap k l y),
      (Equiv.swap i j * Equiv.swap k l) x, (Equiv.swap i j * Equiv.swap k l) y) := by
  rw [cross_sorted h, cross_sorted h']; rfl

set_option maxHeartbeats 4000000 in
lemma cross_tri {i j k : Fin n} (ij : i < j) (jk : j < k) :
    crossBand j k * crossBand i j = crossBand i k * crossBand j k ∧
      crossBand j k * crossBand i j = crossBand i j * crossBand i k := by
  have s := swapTri ij jk
  have ik := ij.trans jk
  constructor <;> (apply Equiv.ext; rintro ⟨z,x,y⟩; rw [cross_mul jk.le ij.le])
  · rw [cross_mul ik.le jk.le, s.1]
    congr 1
    by_cases xi : x = i <;> by_cases xj : x = j <;> by_cases xk : x = k <;>
      subst_vars <;> simp [ordWeight, Equiv.swap_apply_def, *, ij.ne, ij.ne', jk.ne, jk.ne', ik.ne, ik.ne'] <;>
      split_ifs <;> omega
  · rw [cross_mul ij.le ik.le, s.2]
    congr 1
    by_cases xi : x = i <;> by_cases xj : x = j <;> by_cases xk : x = k <;>
      subst_vars <;> simp [ordWeight, Equiv.swap_apply_def, *, ij.ne, ij.ne', jk.ne, jk.ne', ik.ne, ik.ne'] <;>
      split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma cross_four {i j k l : Fin n} (ij : i < j) (jk : j < k) (kl : k < l) :
    crossBand i j * crossBand k l = crossBand k l * crossBand i j ∧
    crossBand i l * crossBand j k = crossBand j k * crossBand i l := by
  have ik := ij.trans jk
  have jl := jk.trans kl
  have il := ij.trans jl
  constructor <;> (apply Equiv.ext; rintro ⟨z,x,y⟩)
  · rw [cross_mul ij.le kl.le, cross_mul kl.le ij.le, swapDj ij jk kl]
    congr 1
    by_cases xi : x = i <;> by_cases xj : x = j <;> by_cases xk : x = k <;> by_cases xl : x = l <;>
      subst_vars <;> simp [ordWeight, Equiv.swap_apply_def, *, ij.ne, ij.ne', jk.ne, jk.ne', kl.ne, kl.ne', ik.ne, ik.ne', jl.ne, jl.ne', il.ne, il.ne'] <;>
      split_ifs <;> omega
  · rw [cross_mul il.le jk.le, cross_mul jk.le il.le, swapNe ij jk kl]
    congr 1
    by_cases xi : x = i <;> by_cases xj : x = j <;> by_cases xk : x = k <;> by_cases xl : x = l <;>
      subst_vars <;> simp [ordWeight, Equiv.swap_apply_def, *, ij.ne, ij.ne', jk.ne, jk.ne', kl.ne, kl.ne', ik.ne, ik.ne', jl.ne, jl.ne', il.ne, il.ne'] <;>
      split_ifs <;> omega

lemma cross_sq {i j : Fin n} (ij : i < j) (z : ℤ) (x y : Fin n) :
    (crossBand i j ^ 2) (z,x,y) = (z + if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then 1 else 0, x,y) := by
  rw [pow_two, cross_mul ij.le ij.le, Equiv.swap_mul_self]
  congr 1
  by_cases xi : x = i <;> by_cases xj : x = j <;> subst_vars <;>
    simp [ordWeight, Equiv.swap_apply_def, *, ij.ne, ij.ne'] <;> split_ifs <;> omega

lemma noWeightAdj {i j a b x y : Fin n} (c : Fin n → ℕ)
    (adj : i.val + 1 = j.val) (he : c i = c j) (hab : c a < c b) (hx : c x = c a) (hy : c y = c b) :
    ordWeight i j x y = 0 := by
  have h : ¬(i < y ∧ y < j) := by omega
  have h' : i < y ∧ y ≤ j → y = j := by intro h; omega
  have bad : ¬(x = i ∧ (i < y ∧ y ≤ j)) := by
    rintro ⟨rfl, h⟩
    rw [h' h] at hy
    omega
  unfold ordWeight
  split_ifs <;> tauto

lemma necessary (c : Fin n → ℕ) (hc : Monotone c) (a b : Fin n) (hab : c a < c b) :
    band a b ^ 2 ∉ Subgroup.closure (omitPair c a b) := by
  obtain ⟨q,hq⟩ := liftBands (n := n) crossBand cross_diag cross_symm cross_tri
    (fun h h' h'' => (cross_four h h' h'').1) (fun h h' h'' => (cross_four h h' h'').2)
  have ab : a < b := lt_of_not_ge (fun h => hab.not_ge (hc h))
  let F : ℤ × Fin n × Fin n → Option ℤ := fun v =>
    if c v.2.1 = c a ∧ c v.2.2 = c b then some v.1 else none
  have hgen : omitPair c a b ⊆ (preserves F).comap q := by
    intro g hg
    change ∀ v, F (q g v) = F v
    rintro ⟨z,x,y⟩
    rcases hg with ⟨i,j,hij,he,rfl⟩ | ⟨i,j,hij,_,_,he,rfl⟩
    · have ij : i ≤ j := by omega
      rw [hq, cross_sorted ij]
      change F (z + ordWeight i j x y, Equiv.swap i j x, Equiv.swap i j y) = F (z,x,y)
      simp only [F, colorSwap c he]
      split_ifs with hh
      · rw [noWeightAdj c hij he hab hh.1 hh.2, add_zero]
      · rfl
    · have ij : i < j := lt_of_not_ge (fun h => hij.not_ge (hc h))
      rw [map_pow, hq, cross_sq ij]
      simp only [F]
      split_ifs with hh hm
      · rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (he.elim (fun h => h hh.1) (fun h => h hh.2)).elim
        · omega
      · simp
      · rfl
  intro hh
  have hf : ∀ v, F (q (band a b ^ 2) v) = F v :=
    (Subgroup.closure_le (K := (preserves F).comap q)).mpr hgen hh
  have bad := hf (0,a,b)
  rw [map_pow, hq, cross_sq ab] at bad
  norm_num [F] at bad

end OMA.S_mo_501892

theorem OMA.solution : type_of% @OMA.S_mo_501892.main := by
  constructor
  · intro n
    obtain ⟨p,hp⟩ := OMA.S_mo_501892.permExists n
    exact ⟨p,hp,OMA.S_mo_501892.generation p hp⟩
  · intro n
    exact OMA.S_mo_501892.necessary