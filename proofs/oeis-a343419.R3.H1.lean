import OMAReductions.R_oeis_a343419_R3

-- Credit: @DoyeonKim3604
-- Source: https://lefttosolve.com/p/oeis-a343419 (via LTS Wiki, #1641924, #2396973)

noncomputable section
open scoped Classical

/- Partial lemma for https://oeis.org/A343419.
   Uses the minimum-gap partition of LTS #2396973 and improves its necessary
   sum bound #1641924. See also Heuberger, On Hamiltonian Toeplitz graphs,
   Corollary 6, for the undirected Hamilton path at t=1.
   https://www.math.aau.at/heuberger/publications/pdf/toeplitz.pdf
   We derive existence at exact minima via a modular ordering, then use
   forced adjacencies to prove uniqueness on the rigid edge.
-/
namespace Gap343419
open OMA.S_oeis_a343419
variable {n m b : ℕ}

def Rise (p : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + d → p i < p j
def Fall (p : Equiv.Perm (Fin n)) (d : ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + d → p j < p i

def Minima (p : Equiv.Perm (Fin n)) (m b : ℕ) : Prop :=
  Rise p m ∧ Fall p b ∧
  (∀ d, 0 < d → d < m → ¬ Rise p d) ∧
  (∀ d, 0 < d → d < b → ¬ Fall p d)

private theorem orderRanks (w : Fin n → ℕ) :
    ∃ p : Equiv.Perm (Fin n), ∀ i j, w i < w j → p i < p j := by
  let val (i : Fin n) := w i * n + i.val
  have mono (i j : Fin n) (h : w i < w j) : val i < val j := by
    have hx := Nat.mul_le_mul_right n (show w i + 1 ≤ w j from h)
    rw [Nat.add_mul, one_mul] at hx
    unfold val
    omega
  have inj : Function.Injective val := by
    intro i j he
    have h : w i = w j := le_antisymm
      (le_of_not_gt (fun h => (mono j i h).ne he.symm))
      (le_of_not_gt (fun h => (mono i j h).ne he))
    unfold val at he
    rw [h] at he
    exact Fin.ext (by omega)
  let D (i : Fin n) := Finset.univ.filter (fun j => val j < val i)
  have l (i : Fin n) : (D i).card < n := by
    have h : D i ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, fun h => ?_⟩
      have hx := h (Finset.mem_univ i)
      simp [D] at hx
    simpa using Finset.card_lt_card h
  let f (i : Fin n) : Fin n := ⟨(D i).card,l i⟩
  have lt (i j : Fin n) (h : val i < val j) : f i < f j := by
    change (D i).card < (D j).card
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hx).2 h⟩
    · intro a
      have hx := a (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
      simp [D] at hx
  have hf : Function.Injective f := by
    intro i j h
    exact inj (le_antisymm (le_of_not_gt (fun a => (lt j i a).ne h.symm))
      (le_of_not_gt (fun a => (lt i j a).ne h)))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
    fun i j h => lt i j (mono i j h)⟩

theorem obstruction (_hm : 0 < m) (hb : b < n) (p : Equiv.Perm (Fin n))
    (hr : Rise p m) (hf : Fall p b) : n + Nat.gcd m b ≤ m + b := by
  let g := Nat.gcd m b
  have dm : g ∣ m := Nat.gcd_dvd_left m b
  have db : g ∣ b := Nat.gcd_dvd_right m b
  let D := Finset.univ.filter (fun i : Fin n => g ∣ i.val)
  have ht : D.Nonempty := ⟨⟨0,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dvd_zero _⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image D p ht
  have di := (Finset.mem_filter.mp hi).2
  change g ∣ i.val at di
  by_cases h : b ≤ i.val
  · let j : Fin n := ⟨i.val-b,by omega⟩
    have hj : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.dvd_sub di db⟩
    exact False.elim ((not_lt_of_ge (hmax j hj)) (hf j i (Nat.sub_add_cancel h).symm))
  · have hg := Nat.le_of_dvd (show 0 < b-i.val by omega) (Nat.dvd_sub db di)
    change n + g ≤ m + b
    by_contra ha
    let j : Fin n := ⟨i.val+m,by omega⟩
    have hj : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dvd_add di dm⟩
    exact (not_lt_of_ge (hmax j hj)) (hr i j rfl)


private theorem potential (hm : 0 < m)
    (h : n + Nat.gcd m b ≤ m + b) :
    ∃ r : Fin n → ℕ, ∀ i j : Fin n,
      (j.val = i.val+m ∨ i.val = j.val+b) → r i < r j := by
  let g := Nat.gcd m b
  let N := m+b
  let L := N/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hm
  have dm : g ∣ m := Nat.gcd_dvd_left m b
  have db : g ∣ b := Nat.gcd_dvd_right m b
  have hgN : Nat.gcd m N = g := by
    dsimp [N,g]; rw [Nat.add_comm, Nat.gcd_add_self_right]
  have cop : (m/g).Coprime L := by
    have c := Nat.coprime_div_gcd_div_gcd (m := m) (n := N) (Nat.gcd_pos_of_pos_left N hm)
    rwa [hgN] at c
  have hl : L*g = N := Nat.div_mul_cancel (dvd_add dm db)
  have hp : 0 < L := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at hl
    unfold N at hl
    omega
  let _ : NeZero L := ⟨hp.ne'⟩
  let z := ((m/g : ℕ) : ZMod L)⁻¹
  have iv : (↑(m/g) : ZMod L)*z = 1 := ZMod.coe_mul_inv_eq_one _ cop
  let f (i : Fin n) : ZMod L := ((↑(i.val/g) : ZMod L) + 1) * z
  have hn (j : Fin n) : f j ≠ 0 := by
    have hj : j.val/g + 1 < L := by
      have lt : (j.val+g)/g < L := by
        rw [Nat.div_lt_iff_lt_mul hg,hl]
        change n+g ≤ N at h
        omega
      rwa [Nat.add_comm, Nat.add_div_of_dvd_right (dvd_refl g), Nat.div_self hg,
        Nat.add_comm] at lt
    intro hf
    have fx : ((↑(j.val/g) : ZMod L) + 1) = 0 := by
      calc
        _ = (↑(m/g) : ZMod L) * f j := by dsimp [f]; rw [mul_left_comm, iv,mul_one]
        _ = 0 := by rw [hf,mul_zero]
    have fj : ((↑(j.val/g + 1) : ZMod L)) = 0 := by push_cast; exact fx
    have e := congrArg ZMod.val fj
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hj,ZMod.val_zero] at e
    exact Nat.succ_ne_zero _ e
  refine ⟨fun j => (f j).val, ?_⟩
  intro i j hij
  have hstep : ((↑(j.val/g) : ZMod L)) = (↑(i.val/g) : ZMod L) + ↑(m/g) := by
    rcases hij with h1|h1
    · rw [h1,Nat.add_comm,Nat.add_div_of_dvd_right dm, Nat.cast_add,add_comm]
    · rw [h1,Nat.add_comm j.val,Nat.add_div_of_dvd_right db, Nat.cast_add]
      have sum : (↑(m/g) : ZMod L) + ↑(b/g) = 0 := by
        rw [← Nat.cast_add, ← Nat.add_div_of_dvd_right dm]
        exact ZMod.natCast_self L
      rw [add_comm ((↑(b/g) : ZMod L)), add_assoc, add_comm ((↑(b/g) : ZMod L)),sum,add_zero]
  have e : f j = f i + 1 := by
    dsimp [f]; rw [hstep, add_right_comm, add_mul,iv]
  have e' : (↑((f i).val+1) : ZMod L) = f j := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one,← e]
  have lt := ZMod.val_lt (f i)
  have hl2 : (f i).val + 1 < L := by
    by_contra! h2
    rw [show (f i).val+1=L by omega,ZMod.natCast_self] at e'
    exact hn j e'.symm
  have st := congrArg ZMod.val e'
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hl2] at st
  exact le_of_eq st


theorem support (hm : 0 < m) (hb0 : 0 < b) (hmb : m ≠ b) (hmn : m < n) (hb : b < n) :
    (∃ p : Equiv.Perm (Fin n), Minima p m b) ↔ n + Nat.gcd m b ≤ m+b := by
  constructor
  · rintro ⟨p,hr,hf,_⟩
    exact obstruction hm hb p hr hf
  intro h
  obtain ⟨r,hr⟩ := potential hm h
  have hn : n < m+b := by have := Nat.gcd_pos_of_pos_left b hm; omega
  let u : Fin n := ⟨n-b,by omega⟩
  let v : Fin n := ⟨n-m,by omega⟩
  let B := ∑ i, r i
  have rb (i : Fin n) : r i ≤ B :=
    Finset.single_le_sum (f := r) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  let w (i : Fin n) := if i = u then 0 else if i = v then B + 2 else r i + 1
  obtain ⟨p,hp⟩ := orderRanks w
  have hu (i : Fin n) (hi : i ≠ u) : p u < p i := by
    apply hp; simp only [w, if_pos,hi,↓reduceIte]
    split <;> omega
  have hv (i : Fin n) (hi : i ≠ v) : p i < p v := by
    have vu : v ≠ u := by dsimp [v,u]; intro h; have hh := congrArg Fin.val h; dsimp at hh; omega
    have := rb i
    apply hp; simp only [w,if_neg vu,hi,↓reduceIte]
    split <;> omega
  have he (i j : Fin n) (e : j.val = i.val+m ∨ i.val = j.val+b) : p i < p j := by
    have hi : i ≠ v := by intro h; subst i; dsimp [v] at e; omega
    have hj : j ≠ u := by intro h; subst j; dsimp [u] at e; omega
    by_cases a : i = u
    · subst i; exact hu _ hj
    by_cases c : j = v
    · subst j; exact hv _ hi
    apply hp
    simpa only [w,if_neg a,if_neg hi,if_neg hj,if_neg c,Nat.add_lt_add_iff_right] using hr i j e
  refine ⟨p, fun i j e => he i j (.inl e), fun i j e => he j i (.inr e), ?_, ?_⟩
  · intro d hd hdm hd'
    let j : Fin n := ⟨v.val+d,by dsimp [v]; omega⟩
    have hj : j ≠ v := by intro hh; have := congrArg Fin.val hh; dsimp [j] at this; omega
    exact (hv _ hj).not_gt (hd' v j rfl)
  · intro d hd hdb hd'
    let j : Fin n := ⟨u.val+d,by dsimp [u]; omega⟩
    have hj : j ≠ u := by intro hh; have := congrArg Fin.val hh; dsimp [j] at this; omega
    exact (hu _ hj).not_gt (hd' u j rfl)


private def Edge (m b : ℕ) (x y : Fin n) : Prop :=
  y.val = x.val + m ∨ x.val = y.val + b

private theorem predEdge (hb : b < n) (ht : n + 1 = m+b) (y : Fin n)
    (hy : y.val ≠ n-b) : ∃ x, Edge m b x y := by
  by_cases h : m ≤ y.val
  · exact ⟨⟨y.val-m,by omega⟩,.inl (Nat.sub_add_cancel h).symm⟩
  · exact ⟨⟨y.val+b,by omega⟩,.inr rfl⟩

private theorem uniqueNext (ht : n+1 = m+b) {x y z : Fin n}
    (e : Edge m b x y) (e' : Edge m b x z) : y = z := by
  apply Fin.ext
  rcases e with h|h <;> rcases e' with g|g <;> omega

private theorem source (hb : b < n) (ht : n + 1 = m+b) (p : Equiv.Perm (Fin n))
    (hp : ∀ x y, Edge m b x y → p x < p y) (y : Fin n) :
    (p y).val = 0 ↔ y.val = n-b := by
  have first (v : Fin n) (hv : (p v).val = 0) : v.val = n-b := by
    by_contra h
    obtain ⟨x,hx⟩ := predEdge hb ht v h
    have := hp x v hx
    omega
  refine ⟨first y,fun e => ?_⟩
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨v,hv⟩ := p.surjective z
  have hv0 : (p v).val = 0 := by rw [hv]
  rwa [show y = v from Fin.ext (e.trans (first v hv0).symm)]

private theorem adjacent (hb : b < n) (ht : n+1 = m+b) (p : Equiv.Perm (Fin n))
    (hp : ∀ x y, Edge m b x y → p x < p y) (x y : Fin n) (hxy : Edge m b x y) :
    (p y).val = (p x).val + 1 := by
  have acc (k : ℕ) (z : Fin n) (hz : (p z).val = k) :
      ∀ i, Edge m b i z → (p z).val = (p i).val + 1 := by
    induction k using Nat.strong_induction_on generalizing z with
    | h k ih =>
      intro i hi
      have lt := hp i z hi
      by_contra h
      obtain ⟨v,hv⟩ := p.surjective ⟨(p i).val+1, by omega⟩
      have hv' : (p v).val = (p i).val+1 := by rw [hv]
      have hvn : v.val ≠ n-b := by
        intro a
        have := (source hb ht p hp v).mpr a
        omega
      obtain ⟨j,hj⟩ := predEdge hb ht v hvn
      have ej := ih (p v).val (by omega) v rfl j hj
      have ji : j = i := p.injective (Fin.ext (by omega))
      subst j
      have vz := uniqueNext ht hj hi
      subst v
      contradiction
  exact acc _ y rfl x hxy

theorem layer_unique (hb : b < n) (ht : n+1=m+b) {p q : Equiv.Perm (Fin n)}
    (hp : Minima p m b) (hq : Minima q m b) : p = q := by
  have ep (x y : Fin n) (e : Edge m b x y) : p x < p y :=
    e.elim (hp.1 x y) (hp.2.1 y x)
  have eq (x y : Fin n) (e : Edge m b x y) : q x < q y :=
    e.elim (hq.1 x y) (hq.2.1 y x)
  have acc (k : ℕ) (y : Fin n) (hy : (p y).val = k) : (p y).val = (q y).val := by
    induction k using Nat.strong_induction_on generalizing y with
    | h k ih =>
      by_cases hy' : y.val = n-b
      · rw [(source hb ht p ep y).mpr hy',(source hb ht q eq y).mpr hy']
      obtain ⟨x,e⟩ := predEdge hb ht y hy'
      have lt := ep x y e
      rw [adjacent hb ht p ep x y e, adjacent hb ht q eq x y e,
        ih (p x).val (by omega) x rfl]
  exact Equiv.ext fun y => Fin.ext (acc _ y rfl)

private lemma noPos {d : ℕ} (_hd : 0 < d) (p : Equiv.Perm (Fin n)) :
    (d : ℤ) ∉ diffSet n p.symm ↔ Rise p d := by
  constructor
  · intro h i j he
    by_contra! hle
    apply h
    refine Finset.mem_image.mpr ⟨(p j,p i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,?_⟩
    simp only [Equiv.symm_apply_apply]
    omega
  · intro h hmem
    obtain ⟨⟨x,y⟩,hu,he⟩ := Finset.mem_image.mp hmem
    have le : x ≤ y := (Finset.mem_filter.mp hu).2
    change ((p.symm x).val : ℤ) - (p.symm y).val = d at he
    have := h (p.symm y) (p.symm x) (by omega)
    rw [p.apply_symm_apply,p.apply_symm_apply] at this
    exact (not_lt_of_ge le) this

private lemma noNeg {d : ℕ} (_hd : 0 < d) (p : Equiv.Perm (Fin n)) :
    -(d : ℤ) ∉ diffSet n p.symm ↔ Fall p d := by
  constructor
  · intro h i j he
    by_contra! hle
    apply h
    refine Finset.mem_image.mpr ⟨(p i,p j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,?_⟩
    simp only [Equiv.symm_apply_apply]
    omega
  · intro h hmem
    obtain ⟨⟨x,y⟩,hu,he⟩ := Finset.mem_image.mp hmem
    have le : x ≤ y := (Finset.mem_filter.mp hu).2
    change ((p.symm x).val : ℤ) - (p.symm y).val = -(d : ℤ) at he
    have := h (p.symm x) (p.symm y) (by omega)
    rw [p.apply_symm_apply,p.apply_symm_apply] at this
    exact (not_lt_of_ge le) this

private def layer (j m b : ℕ) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin j))).image (diffSet j)).filter fun D =>
    m ≠ b ∧ (m : ℤ) ∉ D ∧ -(b : ℤ) ∉ D ∧
    (∀ d : ℕ, 0 < d → d < m → (d : ℤ) ∈ D) ∧
    (∀ d : ℕ, 0 < d → d < b → -(d : ℤ) ∈ D)

private lemma tag {D : Finset ℤ} (hm : 0 < m) (hb : 0 < b) :
    D ∈ layer n m b ↔ m ≠ b ∧ ∃ p : Equiv.Perm (Fin n),
      Minima p m b ∧ D = diffSet n p.symm := by
  constructor
  · intro h
    obtain ⟨hd,hn,hu,hl,hminu,hminl⟩ := Finset.mem_filter.mp h
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hd
    refine ⟨hn,σ.symm,⟨(noPos hm σ.symm).mp hu,(noNeg hb σ.symm).mp hl,?_,?_⟩,rfl⟩
    · exact fun d hp hlt hr => (noPos hp σ.symm).mpr hr (hminu d hp hlt)
    · exact fun d hp hlt hf => (noNeg hp σ.symm).mpr hf (hminl d hp hlt)
  · rintro ⟨hn,p,⟨hu,hl,hminu,hminl⟩,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p.symm,Finset.mem_univ _,rfl⟩,
      hn,(noPos hm p).mpr hu,(noNeg hb p).mpr hl,?_,?_⟩
    · exact fun d hp hlt => Classical.byContradiction fun h => hminu d hp hlt ((noPos hp p).mp h)
    · exact fun d hp hlt => Classical.byContradiction fun h => hminl d hp hlt ((noNeg hp p).mp h)

theorem transfer (hm : 1 ≤ m) (hmn : m ≤ n-2) (hb : 1 ≤ b) (hbn : b ≤ n-2)
    (ht : m+b ≤ n+1) : (layer n m b).card ≤ (layer (n-1) m b).card := by
  by_cases h : (layer n m b).Nonempty
  · obtain ⟨D,hD⟩ := h
    obtain ⟨hne,p,hp,_⟩ := (tag hm hb).mp hD
    have g := obstruction hm (by omega : b < n) p hp.1 hp.2.1
    have gpos := Nat.gcd_pos_of_pos_left b hm
    have single : (layer n m b).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro X hx Y hy
      obtain ⟨_,r,hr,er⟩ := (tag hm hb).mp hx
      obtain ⟨_,s,hs,es⟩ := (tag hm hb).mp hy
      rw [er,es,layer_unique (by omega) (by omega) hr hs]
    obtain ⟨q,hq⟩ := (support hm hb hne (by omega : m < n-1) (by omega : b < n-1)).mpr
      (by omega)
    exact single.trans (Finset.card_pos.mpr
      ⟨diffSet _ q.symm,(tag hm hb).mpr ⟨hne,q,hq,rfl⟩⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
    exact Nat.zero_le _

end Gap343419

theorem OMA.solution : OMA.R_oeis_a343419_R3.H1 := by
  intro n m b hm hmn hb hbn ht
  exact Gap343419.transfer hm hmn hb hbn ht
