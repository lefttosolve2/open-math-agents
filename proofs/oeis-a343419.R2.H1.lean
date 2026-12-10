import OMAReductions.R_oeis_a343419_R2

/-!
# Difference sets of permutations up to size fifteen

For a permutation, record the positive gaps whose pairs always appear in
increasing order, and the gaps whose pairs always appear in decreasing order.
These two sets determine its difference set. Each is closed under addition
while the sum is smaller than the size of the permutation. Transitive closure
of the resulting order constraints uses one bit per ordered pair. A packed
Floyd–Warshall update discards pairs of sets forcing any
unrecorded direction. For the lower bound, explicit permutations realize
strictly increasing codes of the indicated cardinality.

The values are those of Baohua Tian and Alois P. Heinz in OEIS A343419.
The OMA statement is by @bear20252026. The finite cutoff and reduction
are by @danfoinfo-sketch in OMA pull request 170715.
-/

namespace DifferencePatterns

/-- Bits in ascending order of their indices. -/
def bits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k+1, f => 2 * bits k (fun i => f (i+1)) + (f 0).toNat

theorem bits_lt (k : ℕ) (f : ℕ → Bool) : bits k f < 2^k := by
  induction k generalizing f with
  | zero => simp [bits]
  | succ k ih =>
    have h := ih (fun i => f (i+1))
    rw [bits, pow_succ]
    cases f 0 <;> simp <;> omega

theorem bits_test (k i : ℕ) (f : ℕ → Bool) (hi : i < k) :
    (bits k f).testBit i = f i := by
  induction k generalizing i f with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      rw [bits, Nat.testBit_zero]
      cases f 0 <;> simp [Nat.add_mod]
    | succ i =>
      rw [bits, Nat.testBit_succ]
      have hdiv : (2 * bits k (fun i => f (i+1)) + (f 0).toNat) / 2 =
          bits k (fun i => f (i+1)) := by
        cases f 0 <;> simp
        omega
      rw [hdiv]
      exact ih i (fun i => f (i+1)) (by omega)

/-- A gap is monochromatic in the indicated direction if all its pairs agree. -/
def increasing (n d : ℕ) (r : ℕ → ℕ) : Bool :=
  (List.range (n-d)).all fun x => decide (r x < r (x+d))
def decreasing (n d : ℕ) (r : ℕ → ℕ) : Bool :=
  (List.range (n-d)).all fun x => decide (r (x+d) < r x)

@[simp] theorem increasing_iff {n d : ℕ} {r : ℕ → ℕ} :
    increasing n d r = true ↔ ∀ x, x+d < n → r x < r (x+d) := by
  simp only [increasing, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor <;> intro h x hx <;> exact h x (by omega)

@[simp] theorem decreasing_iff {n d : ℕ} {r : ℕ → ℕ} :
    decreasing n d r = true ↔ ∀ x, x+d < n → r (x+d) < r x := by
  simp only [decreasing, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor <;> intro h x hx <;> exact h x (by omega)

def fingerprint (n : ℕ) (r : ℕ → ℕ) : ℕ × ℕ :=
  (bits (n-1) fun i => increasing n (i+1) r,
   bits (n-1) fun i => decreasing n (i+1) r)

theorem up {n d : ℕ} {r : ℕ → ℕ} (hd : 0 < d) (hn : d < n) :
    (fingerprint n r).1.testBit (d-1) = increasing n d r := by
  simp only [fingerprint, bits_test _ _ _ (show d-1 < n-1 by omega)]
  congr 1
  omega

theorem down {n d : ℕ} {r : ℕ → ℕ} (hd : 0 < d) (hn : d < n) :
    (fingerprint n r).2.testBit (d-1) = decreasing n d r := by
  simp only [fingerprint, bits_test _ _ _ (show d-1 < n-1 by omega)]
  congr 1
  omega

/-- Necessary restrictions on the direction of fixed gaps. -/
def closed (n a : ℕ) : Bool :=
  (List.range (n-1)).all fun i =>
    !(a.testBit i) || (List.range (n-(i+2))).all fun j =>
      !(a.testBit j) || a.testBit (i+j+1)

theorem up_closed (n : ℕ) (r : ℕ → ℕ) : closed n (fingerprint n r).1 = true := by
  simp only [closed, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  intro i hi
  by_cases hx : ((fingerprint n r).1).testBit i = true
  · right
    intro j hj
    by_cases hy : ((fingerprint n r).1).testBit j = true
    · right
      have hbit (k : ℕ) (hk : k+1<n) :
          ((fingerprint n r).1).testBit k = increasing n (k+1) r :=
        bits_test (n-1) k _ (by omega)
      rw [hbit i (by omega), increasing_iff] at hx
      rw [hbit j (by omega), increasing_iff] at hy
      rw [hbit _ (by omega), increasing_iff]
      intro x h
      have h₁ := hx x (by omega)
      have h₂ := hy (x+(i+1)) (by omega)
      rw [show x + (i+1) + (j+1) = x + (i+j+1+1) by omega] at h₂
      exact lt_trans h₁ h₂
    · left; simpa using hy
  · left; simpa using hx

theorem down_closed (n : ℕ) (r : ℕ → ℕ) : closed n (fingerprint n r).2 = true := by
  simp only [closed, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  intro i hi
  by_cases hx : ((fingerprint n r).2).testBit i = true
  · right
    intro j hj
    by_cases hy : ((fingerprint n r).2).testBit j = true
    · right
      have hbit (k : ℕ) (hk : k+1<n) :
          ((fingerprint n r).2).testBit k = decreasing n (k+1) r :=
        bits_test (n-1) k _ (by omega)
      rw [hbit i (by omega), decreasing_iff] at hx
      rw [hbit j (by omega), decreasing_iff] at hy
      rw [hbit _ (by omega), decreasing_iff]
      intro x h
      have h₁ := hx x (by omega)
      have h₂ := hy (x+(i+1)) (by omega)
      rw [show x + (i+1) + (j+1) = x + (i+j+1+1) by omega] at h₂
      exact lt_trans h₂ h₁
    · left; simpa using hy
  · left; simpa using hx

end DifferencePatterns

namespace DifferencePatterns

def disjointGaps (n a b : ℕ) : Bool :=
  (List.range (n-1)).all fun j => !(a.testBit j && b.testBit j)

theorem disjoint_actual (n : ℕ) (r : ℕ → ℕ) :
    disjointGaps n (fingerprint n r).1 (fingerprint n r).2 = true := by
  simp only [disjointGaps, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro hand
  simp only [Bool.and_eq_true] at hand
  obtain ⟨hx,hy⟩ := hand
  rw [show (fingerprint n r).1.testBit j = increasing n (j+1) r from
    bits_test (n-1) _ _ hj, increasing_iff] at hx
  rw [show (fingerprint n r).2.testBit j = decreasing n (j+1) r from
    bits_test (n-1) _ _ hj, decreasing_iff] at hy
  exact (lt_asymm (hx 0 (by omega))) (hy 0 (by omega))

def lastGap (n a b : ℕ) : Bool :=
  decide (n ≤ 1) || a.testBit (n-2) || b.testBit (n-2)

theorem last_actual (n : ℕ) (r : ℕ → ℕ) (hr : Set.InjOn r (Set.Iio n)) :
    lastGap n (fingerprint n r).1 (fingerprint n r).2 = true := by
  simp only [lastGap, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hn : n≤1
  · exact Or.inl (Or.inl hn)
  have hne : r 0 ≠ r (n-1) := fun h => (show 0≠n-1 by omega)
    (hr (show 0<n by omega) (show n-1<n by omega) h)
  rcases lt_or_gt_of_ne hne with h | h
  · left; right
    rw [show (fingerprint n r).1.testBit (n-2) = increasing n (n-1) r by
      simpa [Nat.sub_sub] using up (r:=r) (d:=n-1) (n:=n) (by omega) (by omega),
      increasing_iff]
    intro x hx
    have : x=0 := by omega
    simpa [this] using h
  · right
    rw [show (fingerprint n r).2.testBit (n-2) = decreasing n (n-1) r by
      simpa [Nat.sub_sub] using down (r:=r) (d:=n-1) (n:=n) (by omega) (by omega),
      decreasing_iff]
    intro x hx
    have : x=0 := by omega
    simpa [this] using h

def masks (n : ℕ) : List ℕ := (List.range (2^(n-1))).filter (closed n)

end DifferencePatterns

namespace DifferencePatterns
open OMA.S_oeis_a343419

def positions {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℕ) : ℕ :=
  if h : x < n then (σ.symm ⟨x,h⟩).val else 0

theorem positions_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Set.InjOn (positions σ) (Set.Iio n) := by
  intro x hx y hy h
  change x<n at hx
  change y<n at hy
  simp only [positions, dif_pos hx, dif_pos hy] at h
  exact congrArg Fin.val (σ.symm.injective (Fin.ext h))

theorem mem_diff {n : ℕ} {σ : Equiv.Perm (Fin n)} {z : ℤ} :
    z ∈ diffSet n σ ↔ ∃ a b : Fin n, σ.symm a ≤ σ.symm b ∧ (a.val : ℤ) - b.val = z := by
  classical
  simp only [diffSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i,j⟩,h,e⟩
    exact ⟨σ i,σ j,by simpa using h,e⟩
  · rintro ⟨a,b,h,e⟩
    exact ⟨(σ.symm a,σ.symm b),h,by simpa using e⟩

private theorem pos_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    positions σ i.val = (σ.symm i).val := by simp [positions, i.isLt]

theorem absent_pos {n d : ℕ} (σ : Equiv.Perm (Fin n)) (hd : 0 < d) :
    (d : ℤ) ∉ diffSet n σ ↔ increasing n d (positions σ) = true := by
  rw [increasing_iff]
  constructor
  · intro h x hx
    let a : Fin n := ⟨x,by omega⟩
    let b : Fin n := ⟨x+d,hx⟩
    change positions σ a.val < positions σ b.val
    rw [pos_fin, pos_fin]
    apply lt_of_not_ge
    intro hle
    exact h (mem_diff.mpr ⟨b,a,hle,by dsimp [a,b]; omega⟩)
  · intro h hmem
    obtain ⟨a,b,hab,hdiff⟩ := mem_diff.mp hmem
    have hval : b.val+d = a.val := by omega
    have ht := h b.val (by rw [hval]; exact a.isLt)
    rw [hval, pos_fin, pos_fin] at ht
    exact (not_lt_of_ge hab) ht

theorem absent_neg {n d : ℕ} (σ : Equiv.Perm (Fin n)) (hd : 0 < d) :
    -(d : ℤ) ∉ diffSet n σ ↔ decreasing n d (positions σ) = true := by
  rw [decreasing_iff]
  constructor
  · intro h x hx
    let a : Fin n := ⟨x,by omega⟩
    let b : Fin n := ⟨x+d,hx⟩
    change positions σ b.val < positions σ a.val
    rw [pos_fin, pos_fin]
    apply lt_of_not_ge
    intro hle
    exact h (mem_diff.mpr ⟨a,b,hle,by dsimp [a,b]; omega⟩)
  · intro h hmem
    obtain ⟨a,b,hab,hdiff⟩ := mem_diff.mp hmem
    have hval : a.val+d = b.val := by omega
    have ht := h a.val (by rw [hval]; exact b.isLt)
    rw [hval, pos_fin, pos_fin] at ht
    exact (not_lt_of_ge hab) ht

def encode (n : ℕ) (D : Finset ℤ) : ℕ × ℕ :=
  (bits (n-1) fun i => decide ( ((i+1 : ℕ) : ℤ) ∉ D),
   bits (n-1) fun i => decide (-((i+1 : ℕ) : ℤ) ∉ D))

theorem encode_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    encode n (diffSet n σ) = fingerprint n (positions σ) := by
  apply Prod.ext
  · change bits _ _ = bits _ _
    congr 1
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact absent_pos σ (by omega)
  · change bits _ _ = bits _ _
    congr 1
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact absent_neg σ (by omega)

private theorem bounds {n : ℕ} {σ : Equiv.Perm (Fin n)} {z : ℤ} (h : z ∈ diffSet n σ) :
    -(n : ℤ) < z ∧ z < n := by
  obtain ⟨a,b,_,hz⟩ := mem_diff.mp h
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem zero_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 0<n) :
    0 ∈ diffSet n σ := by
  let a : Fin n := ⟨0,hn⟩
  exact mem_diff.mpr ⟨a,a,le_rfl,sub_self _⟩

private theorem diff_subset {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (h : encode n (diffSet n σ) = encode n (diffSet n τ)) : diffSet n σ ⊆ diffSet n τ := by
  intro z hz
  have hb := bounds hz
  cases z with
  | ofNat d =>
    cases d with
    | zero => exact zero_mem τ (by omega)
    | succ k =>
      have hbound : ((k+1 : ℕ) : ℤ) < (n : ℤ) := hb.2
      have hk : k < n-1 := by omega
      have htest := congrArg (fun p : ℕ × ℕ => p.1.testBit k) h
      simp only [encode, bits_test _ _ _ hk] at htest
      by_contra hnot
      have key : decide (((k+1 : ℕ) : ℤ) ∉ diffSet n τ) = true := decide_eq_true hnot
      rw [← htest, decide_eq_true_eq] at key
      exact key hz
  | negSucc k =>
    have hk : k<n-1 := by omega
    have htest := congrArg (fun p : ℕ × ℕ => p.2.testBit k) h
    simp only [encode, bits_test _ _ _ hk] at htest
    by_contra hnot
    have key : decide (-((k+1 : ℕ) : ℤ) ∉ diffSet n τ) = true := decide_eq_true hnot
    rw [← htest, decide_eq_true_eq] at key
    exact key hz

noncomputable def patterns (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact Finset.univ.image fun σ : Equiv.Perm (Fin n) => fingerprint n (positions σ)

theorem count_patterns (n : ℕ) : a343419 n = (patterns n).card := by
  classical
  let ds := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (diffSet n)
  have hinj : Set.InjOn (encode n) (ds : Set (Finset ℤ)) := by
    intro d hd e he h
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.Subset.antisymm (diff_subset σ τ h) (diff_subset τ σ h.symm)
  change ds.card = _
  rw [← Finset.card_image_of_injOn hinj]
  suffices h : ds.image (encode n) = patterns n by rw [h]
  change (Finset.univ.image (diffSet n)).image (encode n) = _
  rw [Finset.image_image]
  apply Finset.image_congr
  intro σ _
  exact encode_perm σ

end DifferencePatterns

namespace DifferencePatterns
open OMA.S_oeis_a343419

/-- Positions of consecutive values are stored in hexadecimal digits, least significant first. -/
def rankWord (w i : ℕ) : ℕ := (w >>> (4*i)) % 16

def validWord (n w : ℕ) : Bool :=
  (List.range n).all fun i => decide (rankWord w i < n) &&
    (List.range i).all fun j => decide (rankWord w j ≠ rankWord w i)

theorem validWord_perm {n w : ℕ} (hv : validWord n w = true) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i<n, positions σ i = rankWord w i := by
  simp only [validWord, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hv
  let g (i : Fin n) : Fin n := ⟨rankWord w i.val,(hv i.val i.isLt).1⟩
  have inj : Function.Injective g := by
    intro i j he
    have h : rankWord w i.val = rankWord w j.val := congrArg Fin.val he
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact False.elim ((hv j.val j.isLt).2 i.val hlt h)
    · exact Fin.ext heq
    · exact False.elim ((hv i.val i.isLt).2 j.val hgt h.symm)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  exact ⟨e.symm, fun i hi => by simp [positions,hi,e,g]⟩

theorem fingerprint_eq {n : ℕ} {r s : ℕ → ℕ} (hrs : ∀ i<n, r i=s i) :
    fingerprint n r = fingerprint n s := by
  apply Prod.ext
  · change bits _ _ = bits _ _
    congr 1
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [increasing_iff, increasing_iff]
    constructor <;> intro h x hx
    · simpa only [← hrs x (by omega), ← hrs _ hx] using h x hx
    · simpa only [hrs x (by omega), hrs _ hx] using h x hx
  · change bits _ _ = bits _ _
    congr 1
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [decreasing_iff, decreasing_iff]
    constructor <;> intro h x hx
    · simpa only [← hrs x (by omega), ← hrs _ hx] using h x hx
    · simpa only [hrs x (by omega), hrs _ hx] using h x hx

def packed (n : ℕ) (p : ℕ × ℕ) : ℕ := p.1 * 2^(n-1) + p.2

def keys (n : ℕ) (ws : List ℕ) : List ℕ :=
  ws.map fun w => packed n (fingerprint n (rankWord w))

def witnessCheck (n : ℕ) (ws : List ℕ) : Bool :=
  ws.all (validWord n) && decide ((keys n ws).IsChain (· < ·))

theorem lower_bound (n : ℕ) (ws : List ℕ) (hw : witnessCheck n ws = true) :
    ws.length ≤ a343419 n := by
  classical
  simp only [witnessCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  rw [count_patterns]
  have hsub : (keys n ws).toFinset ⊆ (patterns n).image (packed n) := by
    intro z hz
    obtain ⟨w,hw',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨σ,hσ⟩ := validWord_perm (hw.1 w hw')
    apply Finset.mem_image.mpr
    refine ⟨fingerprint n (positions σ), Finset.mem_image.mpr ⟨_,Finset.mem_univ σ,rfl⟩,?_⟩
    rw [fingerprint_eq hσ]
  have hnodup : (keys n ws).Nodup := (List.isChain_iff_pairwise.mp hw.2).imp (fun h => ne_of_lt h)
  have hlen : (keys n ws).toFinset.card = ws.length := by
    rw [List.toFinset_card_of_nodup hnodup]
    simp [keys]
  exact hlen ▸ (Finset.card_le_card hsub).trans Finset.card_image_le

end DifferencePatterns

namespace DifferencePatterns

/-- Store rows of fixed width consecutively, beginning with row zero. -/
def lanes (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => 2^w * lanes w k (fun i => f (i+1)) + f 0

theorem lanes_bit {w m i j : ℕ} (f : ℕ → ℕ) (h : ∀ x < m, f x < 2^w)
    (hi : i < m) (hj : j < w) : (lanes w m f).testBit (i*w+j) = (f i).testBit j := by
  induction m generalizing i f with
  | zero => omega
  | succ m ih =>
    rw [lanes, Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [Nat.succ_mul, if_neg (by omega), show i*w+w+j-w = i*w+j by omega]
      exact ih (fun x => f (x+1)) (fun x hx => h _ (by omega)) (by omega)

def reverseMask (n b : ℕ) := bits n fun j => b.testBit (n-1-j)

def initialMatrix (n a b : ℕ) := lanes n n fun i =>
  ((a <<< (i+1)) ||| (reverseMask n b >>> (n-i))) % 2^n

def reach (n g i j : ℕ) : Bool := g.testBit (i*n+j)

def MatrixSound (n g : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ i < n, ∀ j < n, reach n g i j = true → r i < r j

theorem initial_sound (n : ℕ) (r : ℕ → ℕ) :
    MatrixSound n (initialMatrix n (fingerprint n r).1 (fingerprint n r).2) r := by
  intro i hi j hj hb
  simp only [reach, initialMatrix,lanes_bit _ (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) hi hj,
    Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨hij,hu⟩ | hd
  · rw [show j-(i+1)=j-i-1 by omega, up (by omega) (by omega),increasing_iff] at hu
    simpa only [show i+(j-i)=j by omega] using hu i (by omega)
  · by_cases hji : j < i
    · rw [reverseMask,bits_test _ _ _ (show n-i+j<n by omega),
        show n-1-(n-i+j)=i-j-1 by omega,down (by omega) (by omega),decreasing_iff] at hd
      simpa only [show j+(i-j)=i by omega] using hd j (by omega)
    · have hlt := lt_of_lt_of_le (bits_lt n (fun j => (fingerprint n r).2.testBit (n-1-j)))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (show n≤n-i+j by omega))
      simp [reverseMask,Nat.testBit_lt_two_pow hlt] at hd

def singleRound (n k g : ℕ) :=
  let mid := (g >>> (k*n)) % 2^n
  g ||| lanes n n (fun i => if reach n g i k then mid else 0)

theorem round_sound {n k g : ℕ} {r : ℕ → ℕ} (h : MatrixSound n g r) (hk : k<n) :
    MatrixSound n (singleRound n k g) r := by
  intro i hi j hj hb
  have hrow (x) (_ : x < n) : (if reach n g x k then (g >>> (k*n)) % 2^n else 0) < 2^n := by
    split <;> simp [Nat.mod_lt _ (Nat.two_pow_pos _)]
  rw [reach,singleRound,Nat.testBit_or,Bool.or_eq_true,lanes_bit _ hrow hi hj] at hb
  rcases hb with hb | hb
  · exact h i hi j hj hb
  · split at hb
    next hx =>
      rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight] at hb
      exact lt_trans (h i hi k hk hx) (h k hk j hj (by simpa [hj,reach] using hb))
    next => simp at hb

def matrix (n a b : ℕ) :=
  (List.range n).foldl (fun g k => singleRound n k g) (initialMatrix n a b)

theorem matrix_sound (n : ℕ) (r : ℕ → ℕ) :
    MatrixSound n (matrix n (fingerprint n r).1 (fingerprint n r).2) r := by
  have aux (ks : List ℕ) (hk : ∀ k ∈ ks, k<n) (g : ℕ) (hg : MatrixSound n g r) :
      MatrixSound n (ks.foldl (fun g k => singleRound n k g) g) r := by
    induction ks generalizing g with
    | nil => exact hg
    | cons k ks ih => exact ih (fun j hj => hk j (by simp [hj])) _ (round_sound hg (hk k (by simp)))
  exact aux _ (by simp) _ (initial_sound _ _)

theorem lanes_lt {w m : ℕ} (f : ℕ → ℕ) (h : ∀ x < m, f x < 2^w) :
    lanes w m f < 2^(m*w) := by
  induction m generalizing f with
  | zero => simp [lanes]
  | succ m ih =>
    rw [lanes,Nat.succ_mul,pow_add,Nat.mul_comm (2^(m*w))]
    have hc := ih (fun i => f (i+1)) (fun i hi => h _ (by omega))
    have hh := Nat.mul_le_mul_left (2^w) (show lanes w m (fun i => f (i+1))+1 ≤ 2^(m*w) by omega)
    rw [Nat.mul_add_one] at hh
    have := h 0 (by omega)
    omega

theorem lanes_mul (w m a : ℕ) (f : ℕ → ℕ) :
    lanes w m f * a = lanes w m (fun i => f i * a) := by
  induction m generalizing f with
  | zero => simp [lanes]
  | succ m ih => simp only [lanes,Nat.add_mul,Nat.mul_assoc,ih]

def colOnes (n : ℕ) := lanes n n (fun _ => 1)

theorem column_eq {n : ℕ} (hn : 0 < n) (k g : ℕ) :
    (g >>> k) &&& colOnes n = lanes n n (fun i => (reach n g i k).toNat) := by
  have h1 : 1 < 2^n := Nat.one_lt_two_pow hn.ne'
  have hb (i : ℕ) (_ : i<n) : (reach n g i k).toNat < 2^n := by cases reach n g i k <;> simp [h1]
  apply Nat.eq_of_testBit_eq
  intro t
  let i := t / n
  let j := t % n
  have hj : j<n := Nat.mod_lt _ hn
  have ht : i*n+j=t := Nat.div_add_mod' t n
  rw [Nat.testBit_and]
  by_cases hi : i<n
  · rw [← ht, colOnes,lanes_bit _ (fun _ _ => h1) hi hj,lanes_bit _ hb hi hj]
    by_cases hj0 : j=0
    · simp only [hj0,Nat.add_zero,Nat.testBit_shiftRight,Nat.add_comm k,reach,Nat.testBit_zero]
      cases g.testBit (i*n+k) <;> decide
    · have ho : Nat.testBit 1 j = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hj0)
      cases reach n g i k <;> simp [ho]
  · have he : 2^(n*n) ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2)
        (by have := Nat.mul_le_mul_right n (show n ≤ i by omega); omega)
    rw [colOnes, Nat.testBit_lt_two_pow ((lanes_lt (fun _ => 1) (fun _ _ => h1)).trans_le he),
      Nat.testBit_lt_two_pow ((lanes_lt _ hb).trans_le he)]
    simp

def warp (n k g : ℕ) := g ||| (((g >>> k) &&& colOnes n) * ((g >>> (k*n)) % 2^n))

theorem warp_eq (n k g : ℕ) (hn : 0<n) : warp n k g = singleRound n k g := by
  rw [warp,column_eq hn,lanes_mul,singleRound]
  congr 2
  funext i
  cases reach n g i k <;> simp

def warshall (n a b : ℕ) :=
  (List.range n).foldl (fun g k => warp n k g) (initialMatrix n a b)

theorem warshall_sound (n : ℕ) (r : ℕ → ℕ) :
    MatrixSound n (warshall n (fingerprint n r).1 (fingerprint n r).2) r := by
  by_cases hn : 0 < n
  · simpa only [warshall, matrix, funext (fun (g : ℕ) => funext (fun k => warp_eq n k g hn))]
      using matrix_sound n r
  · intro i hi
    omega

end DifferencePatterns

namespace DifferencePatterns

def repeatedUnits (w k : ℕ) : ℕ := (2^(k*w)-1)/(2^w-1)

theorem units_eq (w k : ℕ) (hw : 0 < w) : repeatedUnits w k = lanes w k (fun _ => 1) := by
  have hb : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have h (l : ℕ) : lanes w l (fun _ => 1) * (2^w-1) + 1 = 2^(l*w) := by
    induction l with
    | zero => simp [lanes]
    | succ l ih =>
      simp only [lanes,Nat.succ_mul,pow_add]
      have hbase : 2^w-1+1 = 2^w := by omega
      calc
        2^w * lanes w l (fun _ => 1) * (2^w-1) + (2^w-1) + 1 =
            2^w * (lanes w l (fun _ => 1) * (2^w-1) + 1) := by
              rw [Nat.add_assoc,hbase]
              ring
        _ = _ := by rw [ih,Nat.mul_comm]
  unfold repeatedUnits
  rw [← h k, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

def stencil (n d : ℕ) (forward : Bool) : ℕ :=
  repeatedUnits (n+1) (n-d) <<< (if forward then d else d*n)

theorem stencil_forward {n d x : ℕ} (hx : x+d < n) :
    reach n (stencil n d true) x (x+d) = true := by
  rw [reach,stencil,Nat.testBit_shiftLeft,units_eq _ _ (by omega)]
  simp only [ite_true]
  have e : x*n+(x+d)-d = x*(n+1)+0 := by rw [Nat.mul_add]; omega
  rw [e,lanes_bit _ (fun _ _ => Nat.one_lt_two_pow (by omega)) (by omega) (by omega)]
  simp
  omega

theorem stencil_backward {n d x : ℕ} (hx : x+d < n) :
    reach n (stencil n d false) (x+d) x = true := by
  rw [reach,stencil,Nat.testBit_shiftLeft,units_eq _ _ (by omega)]
  simp only [Bool.false_eq_true,ite_false]
  have e : (x+d)*n+x-d*n = x*(n+1)+0 := by rw [Nat.add_mul,Nat.mul_add]; omega
  rw [e,lanes_bit _ (fun _ _ => Nat.one_lt_two_pow (by omega)) (by omega) (by omega)]
  simp [Nat.add_mul]
  omega

end DifferencePatterns

namespace DifferencePatterns

def compactMatrix (n a b : ℕ) : ℕ :=
  let stripe := repeatedUnits n n
  (List.range n).foldl (fun g k =>
    g ||| (((g >>> k) &&& stripe) * ((g >>> (k*n)) % 2^n))) (initialMatrix n a b)

theorem compact_sound (n : ℕ) (r : ℕ → ℕ) :
    MatrixSound n (compactMatrix n (fingerprint n r).1 (fingerprint n r).2) r := by
  by_cases hn : 0 < n
  · simpa only [compactMatrix,warshall,warp,colOnes, units_eq n n hn] using warshall_sound n r
  · intro i hi
    omega

theorem reached_of_mask {n g a i j : ℕ} (h : g &&& a = a) (ha : reach n a i j = true) :
    reach n g i j = true := by
  have he := congrArg (fun z => Nat.testBit z (i*n+j)) h
  change a.testBit (i*n+j) = true at ha
  simpa [Nat.testBit_and,ha,reach] using he

def fastCheck (n a b : ℕ) : Bool :=
  let g := compactMatrix n a b
  (decide ((a &&& b) % 2^(n-1) = 0) && lastGap n a b) &&
    (List.range n).all (fun i => !(reach n g i i)) &&
    (List.range (n-1)).all fun j =>
      (a.testBit j || !(g &&& stencil n (j+1) true == stencil n (j+1) true)) &&
      (b.testBit j || !(g &&& stencil n (j+1) false == stencil n (j+1) false))

theorem fast_actual (n : ℕ) (r : ℕ → ℕ) (hr : Set.InjOn r (Set.Iio n)) :
    fastCheck n (fingerprint n r).1 (fingerprint n r).2 = true := by
  have ok := compact_sound n r
  have dis := disjoint_actual n r
  simp only [disjointGaps, List.all_eq_true,List.mem_range,Bool.not_eq_true'] at dis
  simp only [fastCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true',
    Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨?_,last_actual n r hr⟩,?_⟩,?_⟩
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n-1 <;> simp [Nat.testBit_and,Nat.testBit_mod_two_pow,hj,dis]
  · intro i hi
    apply Bool.eq_false_iff.mpr
    exact fun h => (lt_irrefl _) (ok i hi i hi h)
  · intro j hj
    constructor
    · by_cases ha : (fingerprint n r).1.testBit j = true
      · exact Or.inl ha
      · right
        apply Bool.eq_false_iff.mpr
        intro he
        apply ha
        rw [show (fingerprint n r).1.testBit j = increasing n (j+1) r from bits_test (n-1) _ _ hj,
          increasing_iff]
        intro x hx
        exact ok x (by omega) _ hx (reached_of_mask (eq_of_beq he) (stencil_forward hx))
    · by_cases hb : (fingerprint n r).2.testBit j = true
      · exact Or.inl hb
      · right
        apply Bool.eq_false_iff.mpr
        intro he
        apply hb
        rw [show (fingerprint n r).2.testBit j = decreasing n (j+1) r from bits_test (n-1) _ _ hj,
          decreasing_iff]
        intro x hx
        exact ok _ hx x (by omega) (reached_of_mask (eq_of_beq he) (stencil_backward hx))

def counts (n : ℕ) (bs xs : List ℕ) :=
  (xs.map (fun a => (bs.filter (fastCheck n a)).length)).sum

theorem upper_grouped (n : ℕ) (bs : List ℕ) (groups : List (List ℕ))
    (hb : masks n = bs) (hg : groups.flatten = bs) :
    OMA.S_oeis_a343419.a343419 n ≤ (groups.map (counts n bs)).sum := by
  classical
  let pairs := bs.flatMap fun a => (bs.filter (fastCheck n a)).map (fun b => (a,b))
  have hu : (patterns n).card ≤ pairs.length := by
    apply le_trans (Finset.card_le_card (t:=pairs.toFinset) ?_) pairs.toFinset_card_le
    intro pt hp
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hp
    let r := positions σ
    have hu : (fingerprint n r).1 ∈ bs := by
      rw [← hb]; exact List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt _ _),up_closed n r⟩
    have hd : (fingerprint n r).2 ∈ bs := by
      rw [← hb]; exact List.mem_filter.mpr ⟨List.mem_range.mpr (bits_lt _ _),down_closed n r⟩
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,hu,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨hd,fast_actual n r (positions_injective σ)⟩,rfl⟩⟩)
  rw [count_patterns]
  apply hu.trans_eq
  have hlen : pairs.length = counts n bs bs := by
    simp only [pairs,List.length_flatMap,List.length_map,counts]
  rw [hlen]
  conv_lhs => arg 3; rw [← hg]
  simp only [counts,List.map_flatten,List.sum_flatten,List.map_map]
  rfl

end DifferencePatterns

namespace DifferencePatterns
open OMA.S_oeis_a343419

/-- Sequence values recorded by Baohua Tian and Alois P. Heinz (OEIS A343419). -/
def table : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | 5 => 12
  | 6 => 24
  | 7 => 34
  | 8 => 62
  | 9 => 88
  | 10 => 148
  | 11 => 208
  | 12 => 360
  | 13 => 466
  | 14 => 784
  | 15 => 1082
  | _ => 0

/-- One order of positions, packed in base 16, for each realized difference pattern. -/
private def words0 : List ℕ :=
    [0x0]

private def words1 : List ℕ :=
    [0x0]

private def words2 : List ℕ :=
    [0x1,0x10]

private def words3 : List ℕ :=
    [0x102,0x12,0x201,0x210]

private def words4 : List ℕ :=
    [0x2103,0x1032,0x123,0x1302,0x3012,0x2031,0x3120,0x3210]

private def words5 : List ℕ :=
    [0x3412,0x20314,0x10423,0x2143,0x1234,0x24013,0x41032,0x31042,0x41302,0x41230,
      0x42301,0x43210]

private def words6 : List ℕ :=
    [0x423105,0x203514,0x310245,0x31425,0x102453,0x21435,0x12345,0x325014,0x135024,0x351024,
      0x251403,0x254103,0x512304,0x401523,0x412053,0x304152,0x310452,0x352041,0x540213,0x420531,
      0x451302,0x523401,0x542301,0x543210]

private def words7 : List ℕ :=
    [0x5014236,0x531642,0x2053416,0x3041526,0x3104625,0x4321056,0x2035146,0x2041365,0x2031546,0x1203456,
      0x214365,0x123456,0x2650143,0x2461035,0x4610235,0x2503614,0x3561204,0x5430261,0x5210634,0x5320164,
      0x4012563,0x6235104,0x4163052,0x3641052,0x3625140,0x5264013,0x6510243,0x5310642,0x6425103,0x6512340,
      0x4625130,0x6453102,0x6452310,0x6543210]

private def words8 : List ℕ :=
    [0x52043716,0x51306247,0x50142637,0x5124673,0x51324076,0x32064175,0x31504276,0x30516274,0x30145267,0x5143267,
      0x4136257,0x21403576,0x1326475,0x21054367,0x10325467,0x1234567,0x52374106,0x25470136,0x13570246,0x53702416,
      0x35712046,0x42763105,0x24761035,0x46012735,0x36105724,0x47326105,0x47362015,0x37261504,0x47603215,0x37526014,
      0x36751204,0x72056314,0x60137425,0x60312745,0x51207643,0x61032475,0x50261374,0x51026374,0x40516273,0x50142763,
      0x40152673,0x41206573,0x25740361,0x42760153,0x37542160,0x73560214,0x61743250,0x54016732,0x64130752,0x53106742,
      0x36724501,0x74623150,0x67251403,0x76254103,0x57306421,0x64207531,0x47536012,0x75461032,0x76352401,0x67354021,
      0x76542301,0x76543210]

private def words9 : List ℕ :=
    [0x740362158,0x170358246,0x56241783,0x501268347,0x370215486,0x305417628,0x502174638,0x405162738,0x512037846,0x401625738,
      0x250136784,0x632140578,0x127043856,0x61352847,0x251046837,0x54271368,0x230641785,0x13642875,0x305162748,0x310452678,
      0x210473865,0x102473685,0x214053786,0x203164758,0x120356487,0x103246578,0x12345678,0x653801427,0x426813057,0x246810357,
      0x648021537,0x468021357,0x538427016,0x258147036,0x547813206,0x358712046,0x683420157,0x471058326,0x462108735,0x360147825,
      0x583714026,0x487350216,0x468317205,0x468723015,0x628017534,0x354026871,0x702145836,0x601723845,0x630218754,0x735120486,
      0x507216483,0x631420785,0x510723864,0x531207684,0x841673025,0x631852074,0x715823046,0x638520174,0x724861035,0x527841063,
      0x382564071,0x748236105,0x836172405,0x837261504,0x846712035,0x738516204,0x837561024,0x780125643,0x742018563,0x753021864,
      0x630741852,0x631047852,0x782460135,0x384650712,0x836742150,0x843617520,0x753018642,0x758326104,0x784256103,0x847261503,
      0x876245013,0x864127530,0x846735021,0x876450123,0x786524130,0x784561320,0x876543120,0x876543210]

private def words10 : List ℕ :=
    [0x2915406873,0x4270195836,0x5408316729,0x6017238549,0x743128956,0x3841602795,0x6012395847,0x713245896,0x5026138749,0x4120579638,
      0x167892435,0x6402851397,0x5401267389,0x1073259846,0x1270936584,0x271483695,0x4061538297,0x4051628397,0x5321069487,0x4105268379,
      0x4012586379,0x2146703985,0x1208435976,0x371245869,0x1503287469,0x3056218497,0x4205316879,0x314852796,0x152638497,0x3104725986,
      0x2045137689,0x1203754968,0x3120657489,0x1025364879,0x1035246987,0x1024365879,0x123456789,0x4297831605,0x5274910638,0x2398610475,
      0x3175920648,0x1357902468,0x7269504138,0x4379150268,0x2579031468,0x6548912307,0x3469812057,0x2469810357,0x5790164328,0x4791530268,
      0x2580369147,0x6481932507,0x3685920147,0x6598142307,0x4698031257,0x5478902316,0x3578902146,0x7916345028,0x5721089436,0x5832016947,
      0x3704815926,0x4702158936,0x4917380625,0x5937801246,0x4958102736,0x5937480126,0x4938271605,0x3897620514,0x6983210457,0x5893174206,
      0x5894732106,0x5798031426,0x4869371205,0x4768932015,0x8061934275,0x8064192753,0x8432109765,0x7032198546,0x8034172956,0x7310294856,
      0x7235019846,0x6132079854,0x8246170395,0x7420853196,0x7103592486,0x7423108596,0x6012847395,0x5061728394,0x6104387295,0x7145302896,
      0x6102743895,0x6312095874,0x6123507984,0x5013826794,0x5231067894,0x8259470163,0x7149620385,0x8157692043,0x7193465082,0x6594283170,
      0x6295184073,0x3867912450,0x6289530174,0x8596231047,0x8350197624,0x8269570314,0x8497360215,0x8497326105,0x5897401362,0x7934108256,
      0x6702398154,0x8452019673,0x6501387924,0x8642310975,0x6403178952,0x7503128964,0x6410279853,0x5918370624,0x7419630852,0x7853904216,
      0x9834761205,0x7849512036,0x7496283051,0x8927460315,0x5948372610,0x6894315702,0x5984713602,0x9835671024,0x8961234075,0x8623097451,
      0x8641039752,0x7531089642,0x9683157204,0x8947613052,0x6984537012,0x7984031562,0x8642097531,0x9678315204,0x9684157203,0x8947261503,
      0x9678245103,0x9843657201,0x8697425013,0x9675821430,0x9684725130,0x7896425310,0x8976453201,0x9876543210]

private def words11 : List ℕ :=
    [0x9067451823a,0x6417085392a,0x850236a7149,0x7024198356a,0x369052178a4,0x35071864a29,0x8623149a75,0x1560239a784,0x592641037a8,0x180329564a7,
      0x7402185396a,0x1830264a795,0x6031728495a,0x5061728394a,0x74123985a6,0x483215069a7,0x61309257a48,0x6012395784a,0x64120379a58,0x5023619784a,
      0x5021396784a,0x6917452038a,0x2187034a965,0x6205178439a,0x10832946a57,0x613208745a9,0x701436285a9,0x6153092847a,0x3845216a97,0x4105627938a,
      0x512046a9378,0x4805312679a,0x501279348a6,0x420765319a8,0x1602379458a,0x641302857a9,0x520731946a8,0x40517263a98,0x1062738495a,0x31270496a85,
      0x4106257398a,0x4021587369a,0x6324501a789,0x1460279358a,0x4208173596a,0x310286459a7,0x5243017a689,0x13725846a9,0x1530264a789,0x3041628597a,
      0x105237649a8,0x415239678a,0x421537689a,0x105423769a8,0x21536497a8,0x103265487a9,0x103246587a9,0x123456789a,0x1a985604372,0x6285a130749,
      0x6359a021478,0x2486a301759,0x1468a302579,0x875a0142639,0x376a4081259,0x468a1023579,0x764a9325018,0x4598a103267,0x257a9401368,0x85a63210749,
      0x6293074a518,0x57a48102369,0x3590176a248,0x54a71396028,0x47a13690258,0x72a59430618,0x4697a031258,0x759a6302418,0x579a0143268,0x65a94182307,
      0x36a92580147,0x65a98403217,0x468a9123057,0x5907642a318,0x691027a4358,0x6902147a538,0x5812069a347,0x69423017a58,0x48102695a37,0x5730219a846,
      0x471025a9836,0x7925a361048,0x6a459238017,0x795a1406238,0x492705a3816,0x3a967510824,0x6a934710528,0x497205a8316,0x389a1467025,0x38679a14205,
      0x4a739628105,0x69a81305427,0x589a4370216,0x578a9041326,0x65890413a72,0x914073a2658,0x9013624a587,0x832105a9746,0x724a8301965,0x562079318a4,
      0x815320a4967,0x8152304a967,0x7210853a964,0x70214698a35,0x957624310a8,0x702419a3685,0x720841953a6,0x8306521a497,0x7103258a694,0x85023164a97,
      0x73028614a95,0x70234186a95,0x610832947a5,0x71230468a95,0x61309248a75,0x634102a8795,0xa3187920456,0x813a7602945,0x7483a602195,0x6183a507294,
      0x613a8502974,0xa7369401258,0x752a8304196,0x825a9710346,0x725a9610384,0x5a849013672,0x83a71406295,0xa5496823107,0x7396a502184,0x9548a073126,
      0x739a5162084,0x46a89302571,0x63a98512074,0x8a601237495,0x937024a5816,0x39a52874160,0x6a379452081,0xa3789410526,0x693a5824170,0xa4938271605,
      0x6958a243170,0x948a0156327,0x5a863924170,0x94a75801236,0x84a97530216,0x94a67382015,0xa4986713025,0x58709146a23,0x950712a6384,0x9632051a784,
      0x8610359a724,0x97461203a85,0x85209631a74,0x852130a7964,0x8643210a975,0x74019528a63,0x75320198a64,0x857a2643910,0x7519a420863,0x9a276048153,
      0xa5694183072,0x74a96132850,0x97a63512084,0xa9275841306,0x86a95410372,0xa8397246015,0xa8379562104,0x894710a5362,0x8653019a742,0x9753102a864,
      0x864021a9753,0xa7819360524,0xa9743681205,0x9a843760215,0x94a67530812,0x7a569438201,0x9a378615240,0xa5938271604,0xa6829743015,0xa8496273150,
      0x9a468732051,0x67a81905342,0x975310a8642,0xa8926570341,0xa8763921504,0x9a753861204,0xa7584196023,0x9a758326014,0xa8962574130,0x7a695834201,
      0x79a46823510,0xa9567481203,0x98a57426013,0xa9786531240,0xa8957361402,0xa9768452130,0x9a867542301,0xa9876543210]

private def words12 : List ℕ :=
    [0x3a2690718b54,0x932501a4768b,0x1a403576b829,0x8521309b674a,0x96315028b74a,0x67218935ba4,0x2905137a8b46,0x4510836ba729,0x18032954ba67,0x61230a98745b,
      0xa75142693b8,0x3702a59814b6,0x812943a65b7,0x49120835b6a7,0x408126579a3b,0x7132a460b859,0x73018542ba69,0x71203496ba58,0x721834a59b6,0x48215307b9a6,
      0x60139247b85a,0x602134ba9857,0x9208641375ba,0x35a2048b7169,0x21869043b7a5,0x281305a9476b,0x19340872b65a,0x18304295a67b,0x23971056ba84,0x6102398754ba,
      0x594612308b7a,0x3620a741b859,0x175024983b6a,0x701326a5849b,0x12803594a6b7,0x1728394a5b6,0x5140269a738b,0x38054126ab79,0x7321a459b68,0x260183749a5b,
      0x307251a4b986,0x632184a795b,0x164302798a5b,0x965148273ab,0x1840629537ab,0x106729548a3b,0x630941a52b78,0x451026a8379b,0x6058231a47b9,0x12380746ab95,
      0x643012975ab8,0x2603814a75b9,0x351206a9847b,0x3076195284ba,0x34107862b9a5,0x604219358ab7,0x623179458ba,0x2743105a69b8,0x351962a74b8,0x23019584b6a7,
      0x21738495a6b,0x401278536ab9,0x401625839a7b,0x1520368a479b,0x6034215b79a8,0x2406351a879b,0x52014a3679b8,0x420186359a7b,0x4015329786ba,0x2106437a59b8,
      0x531264a798b,0x1236495a7b8,0x3014526978ba,0x3042187a56b9,0x301524967a8b,0x31024586a79b,0x2031548697ab,0x1205437698ba,0x214356879ba,0x123456789ab,
      0x725a6b314908,0x614ba9203857,0x65749b01328a,0x5284b90173a6,0x32967b10854a,0x23769b10548a,0x13579b02468a,0x186a5b307294,0x286b940153a7,0x6598b120437a,
      0x5298b043167a,0x3579b102468a,0x7854ab612309,0x5278ab410639,0x5639ab412078,0x2658ba104379,0x2468ba103579,0x956b4237810a,0x537ab2184069,0x359b6028147a,
      0x845b723a6019,0x378b256a1049,0x258b147a0369,0x785a2b364019,0x35b8a7210496,0x258a7b031469,0x782ab4536019,0x64a9b0152378,0x468ba0312579,0x764ab9512308,
      0x459ba7321086,0x357a9b102468,0x82b5467a3109,0x73a50194b628,0x68b49230157a,0x47a0158b2369,0x46a21087b359,0x3691047ba258,0x83a65b704219,0x57a38b421069,
      0x74b62a519308,0x37b26a159048,0x2a6b54817093,0x48b7a2510369,0x5796ab142038,0x4697ab301258,0x6ba834105297,0x68ba30145279,0x73ba62594108,0x46ba31982057,
      0x74a92b506318,0x47ba69213058,0x569ab3724018,0x57ab91043268,0x65ba98124037,0x4689ab301257,0x384259ab7106,0x5a61027b8439,0x7a351209b468,0x683210b9a457,
      0x7a1432508b69,0x5720a831b946,0x5902317a8b46,0x69140238ba57,0x48026a159b37,0x5813026b9a47,0x8b7365a12409,0x4916b3805a27,0x8a356b720419,0x6ab591203748,
      0x7a65b3942018,0x4976ab320518,0x8a7b40132569,0x5a38026b4917,0x697b254a1038,0x7b3956a21408,0x7b596a024138,0x6b592a380417,0x5b4a39281706,0x795ba2604318,
      0x4b96a2830715,0x6b589a102437,0x7ba053268149,0x5982106ab437,0x3b9671a45208,0x4ab259168037,0x69b54a328017,0x7a96b4021358,0x6b9583a24107,0x5a96b8132407,
      0x59b47a318206,0x79ab21354608,0x58ab37290416,0x6b8a35912047,0x5ba943872106,0x6a9b58432107,0x59ab47381026,0x69a8b4250317,0x5b9784a21036,0x5ba879204316,
      0xa10753b68429,0xa65130b87249,0x9608254b71a3,0x902137ba4568,0x76934021a8b5,0x9120a357b468,0x935210a7b684,0x9321480ab576,0x852301a9b647,0xa08657132b49,
      0x4806725b1a93,0x801923a45b67,0x9170536a2b48,0x802641a93b75,0x92364810ab57,0x81059326ab47,0x82503194ba67,0x8204631b9a57,0x731205a8b946,0xa762503481b9,
      0x92640a3871b5,0x932701b458a6,0x9307215b46a8,0x8321095b74a6,0x8031529b74a6,0x94371205b6a8,0x81039256b4a7,0x83210945b6a7,0x816320a5b794,0x72019385b4a6,
      0x60718293a4b5,0x8403215b96a7,0x73210a5984b6,0x518320679ab4,0x845629310ab7,0x83120a6549b7,0x802635a14b97,0x501862973ab4,0x820134596ab7,0x70321a4958b6,
      0x720315a849b6,0x602813974ab5,0x82437051b9a6,0x704281639ab5,0x72035a4189b6,0x60139724ba85,0x735201b4a986,0x60417283b9a5,0x7045213a98b6,0x6241093b78a5,
      0x604231ba9785,0x6398b24157a0,0x842a6b301957,0x9632b84501a7,0x6294b80173a5,0x7349b61208a5,0x83b596420a17,0x953b872140a6,0x946a8b201537,0x754ab8031296,
      0xa54b07639128,0x96b8401235a7,0x72a5083b6194,0x56b913a70284,0x73b862a50194,0x4ab892173560,0x74b8a6102395,0x6498ab351270,0x82ba76430195,0x67ab45921380,
      0x73ba62950184,0x65a9b7204183,0x749ba6210385,0x6b3a07491582,0x84a02695b137,0xa470318b5926,0x684120ab9573,0x79b1a6234085,0x96b53a418207,0xa5b297304618,
      0x94b6a8203517,0x8ba760124395,0xa48b52691037,0xa38b69415207,0x95b84a327016,0x698ba0213475,0x94b873a61205,0xa48b76920315,0xba4159762308,0x984210ab5637,
      0xa802541b9637,0x8703129ba645,0x95123a70b684,0x9501a642b783,0x860412a9b735,0x8753012a9b64,0x760321ab9854,0xa86123450b97,0x950132b76a84,0x840951a62b73,
      0x9602431b7a85,0x853210ba6974,0x97251034ab86,0x75209831ba64,0x842160a5b973,0x8632401a9b75,0x753210a89b64,0x9b3815a27046,0x9631b8520a74,0x9b654a812307,
      0x942b85601a73,0xba3568921407,0x852ba7410963,0x865b39a04271,0x7ba396510824,0xab5478290316,0xb5698a324071,0x7a8b12306954,0x7a46018b5923,0x49ab28570631,
      0xb6954a371280,0xb4839a706152,0xb596a3841072,0xb5a493827160,0xba5837942106,0x587a93b40621,0x96b842a51073,0x79a3b4561802,0xab4786192035,0xab4869273105,
      0xa5b798134260,0xb95624a83170,0x983420ba5671,0xa764021b8953,0x956013ab7824,0xa8624031b975,0x9630a741b852,0x964130a7b852,0x9753102ab864,0x864210a9b753,
      0xab6187930245,0xb74a85312960,0x8ba297165034,0x9ba267840153,0xb983672a5104,0xba4839516270,0x7ab486029315,0xb68a54913702,0xb69a85142730,0x9576a14b8203,
      0xa68402b79513,0xa864201b9753,0x975310ab8642,0x98b715a30462,0x8b62a4951730,0x78ba43690125,0x7b864a395012,0xa6b839417205,0x8b972a541603,0x7b6a49382510,
      0xb7a946518203,0x7ab496382051,0x9b8a36751024,0xb8a741095362,0xa86420b97531,0xb976a4538210,0xb9674a810253,0xb79a46582103,0xab8936047512,0x79b48a356021,
      0x8b694a371502,0x9b6a48271503,0xba8597436102,0xb9678a430152,0x8b96a5472031,0xab9756840213,0xb9a784625130,0xba8796354201,0xba8975634201,0xba9876543210]

private def words13 : List ℕ :=
    [0xb762a1458309c,0x907136a4b258c,0xa201748c6359b,0x912530ba4768c,0x70128cb49536a,0x9015a326b847c,0x2957103acb684,0x831042bca5679,0x725031a98c64b,0x4a92310865cb7,
      0x904821a37b65c,0x740951a62b83c,0x1a506239c7b84,0x954231cb8a76,0x94015328bc76a,0x64208571b9a3c,0x821340a79b65c,0x49352106acb78,0x7532108cab649,0x1b85276430ac9,
      0x14096572bca83,0x5072418bc963a,0xa168293b57c4,0x8034291b76a5c,0x802531ba7694c,0x192476b05c3a8,0x80129346a5b7c,0x290615a37c8b4,0x736201a894b5c,0x8213a495c7b6,
      0x60718293a4b5c,0x19640532ac7b8,0x71230958c4b6a,0x48230169ba5c7,0x932517680ab4c,0x391204b587ac6,0x1704932ba5c86,0x5016827b39c4a,0x39401625a8cb7,0x7215083a6c94b,
      0x714302b869a5c,0x610823a74b95c,0x68215304cab97,0x8513a624b9c7,0x84312957cba6,0x601379248bc5a,0x725014a39c86b,0x601273a489b5c,0x75201348ab96c,0x173502a4b89c6,
      0x7524318ab9c6,0x7ab84629135c,0x396014ac7528b,0x2a673149b8c5,0x645102ac9738b,0x381507a64c2b9,0x59106a237c48b,0x25816039cab47,0x54a102398cb67,0x139024a65bc87,
      0x357210b689a4c,0x538217b0a94c6,0x740813b5296ac,0x710823a46b59c,0x49032615c8b7a,0x24950138ca7b6,0x3620a7185b94c,0x70248136b95ac,0x732401958b6ca,0x713924a58b6c,
      0x7451320ba86c9,0x308152946acb7,0x723541cba869,0x7064c93251ab8,0x91352b6784ca,0x6503279814acb,0x183024a9675bc,0x103a729865bc4,0x2096431b8a75c,0x43902156ac78b,
      0x1296435abc78,0x61a0425893b7c,0x409162a375c8b,0x2490136a85c7b,0x52930174c8b6a,0x20836194a7c5b,0x618293a4b5c7,0x1082453b97a6c,0x309612745ba8c,0x37106824ba59c,
      0x170542a3c96b8,0x201965483bca7,0x261049387c5ab,0x2603149b875ac,0x6012b53a4c798,0x3812069547abc,0x721460853ab9c,0x5218739a4bc6,0x53120a6847cb9,0x1450a382c97b6,
      0x4172065b389ac,0x236017a4895bc,0x401652973ba8c,0x1640327b958ac,0x621403c58b97a,0x4102a735b869c,0x60413a2578c9b,0x12309564ba78c,0x5230a19486b7c,0x410732859b6ac,
      0x50128374b69ac,0x30617294a5b8c,0x250318a7469cb,0x130742958a6cb,0x12048635ba97c,0x43251086ab9c7,0x5314682b7a9c,0x263419758cab,0x14253976cba8,0x538214769acb,
      0x40153269a7bc8,0x1634295b7a8c,0x1052637498acb,0x31245967ba8c,0x410326589ca7b,0x153284697bca,0x2104387569abc,0x1042537698acb,0x1203547968bca,0x1032456798acb,
      0x123456789abc,0x63ac491508b27,0x3947ca81206b5,0x6932ac845107b,0x62a4c805193b7,0x43a98c102657b,0x164a9c205378b,0x1468ac203579b,0xa657c3829041b,0x5194ca682073b,
      0x4a96c0172835b,0x386ac1402759b,0x468ac3021579b,0x9658bc073214a,0x396bc801254a7,0x367bac4125089,0x368acb1205479,0x3579bc120468a,0xa63c57918420b,0x739c6a450128b,
      0x68ac31452079b,0x258b0369c147a,0x39c7b640821a5,0x639acb4125078,0x469c8b302157a,0x678bc1905234a,0x64a9b25c03187,0x379cb4261058a,0x875bca4163029,0x65ba9c1402378,
      0x468acb2013579,0xa6c035172894b,0x2b74053c981a6,0x4b718205c93a6,0x65a12078cb349,0x5ac234786019b,0x47a1028bc5369,0x58b31027ac469,0x46a12078cb359,0x98c7164b3052a,
      0x69c2358b1047a,0x6c83b940512a7,0x69b58c103247a,0x3b6ca85207194,0x69b8c4132057a,0x87b6c42a53019,0x48c7a16b32059,0x67a8bc2543019,0x57a8bc1042369,0x74cb0a3695128,
      0x69cb14832057a,0x87ca516b42039,0x58ca247b10369,0x84ba6c5027319,0x47ab8c5203169,0x47bac59623018,0x58cab31640279,0x4ac8729b30156,0x47bac16932058,0x76b9ac1305428,
      0x579cba0142368,0x3a1c74590b628,0x8b13059c2467a,0x8b012639c457a,0x7a02138cb5469,0x8b1056249c37a,0x6a037b148c259,0x6a01237c9b458,0x7a130249cb568,0x6923017abc458,
      0x8b3620174ac59,0x5a10738b26c49,0x4905a16b27c38,0x4a250197b8c36,0x4906215ac7b38,0x7a1524309cb68,0x59106b237ca48,0x5913207a6bc48,0x69024318cba57,0x5820316acb947,
      0x9c257b468103a,0x7ac3904562b18,0x49b8ca3107625,0x8c5a064713b29,0x6b390147c5a28,0x8a5b7c1264039,0x8b7ac20143659,0x7c6ba90251348,0x8cb165932047a,0x6a92037cb5148,
      0x6a930427bc518,0x5a82106cb9347,0x79c2a65b01348,0x7ac4b95032168,0x7ba4c82560319,0x7cb4a62905318,0x7cb59a4261308,0x8cab523071469,0x79ca651b23408,0x7c9b4a3605128,
      0x6bac829314057,0x59ca816b42037,0x6b98ac4513027,0x924c61a38b507,0x2483b0a7695c1,0xb0169243c758a,0x9461302bac857,0xb25967301c48a,0xa142506c7b398,0xa0348217cb659,
      0x9243170bca568,0x8a19456230bc7,0xa4310b5826c79,0x9038512b4ca67,0xa1803276c5b49,0x92015b43a6c78,0x58012397bc6a4,0xa20351674bc98,0x91503b462ac78,0x9063214b5ca78,
      0x92436081cab57,0x80423a169cb57,0x653021b8a79c4,0xb1723059846ca,0xa403215c678b9,0xa0548621c37b9,0x61a320589bc74,0x91047328ba5c6,0x9421530c6a7b8,0x94310582cb6a7,
      0x80235619ac4b7,0x946c712530ab8,0x90164a3285cb7,0x9023617c45ab8,0x92015763c4ab8,0x83042b6195ca7,0x8235014ba79c6,0x841207b63ac95,0x82501b463ac97,0x8245013a69bc7,
      0x846135209cab7,0x71250943cba86,0x73450129cb8a6,0x793b1c642a085,0xa513c89402b67,0xa7254c96130b8,0x8316ca7204b95,0xc23b96a801754,0x943c7a8012b56,0xa761c935240b8,
      0x72a5c830194b6,0x734cab0521986,0x7958cb61430a2,0x673bca5102894,0x9357bc81240a6,0x7349bc60218a5,0xa4b8c23190567,0x964ca583102b7,0xc658b347a1209,0x926c815b704a3,
      0x47b9c82035a61,0x847c9b61203a5,0x389bc751264a0,0x963bc852401a7,0xb765ac9132408,0x846bac7023195,0xc57a046b38129,0x96cb4132705a8,0x87b94c62503a1,0x95b74c83012a6,
      0xc57b26a149038,0x83c72b61a5094,0x5c9b846301a72,0x95b7c823041a6,0xc75b49a630128,0x83c6ba7105294,0x87cab04135296,0x95cb8231604a7,0x75ca62b941380,0x84ac731b62095,
      0x5ca7b83420961,0x84ba7c6102395,0x4bac875130962,0x85bac73214096,0xb56ca89143027,0x749abc6023185,0xc6a1053b84729,0x5b719306c82a4,0xa581024bc6937,0xa573120bc8946,
      0xc6941b5820a37,0xb8c163a740529,0x4ba3c58067291,0xb7c6395a02418,0xa6c47b9013258,0xb3ca814652907,0xb4c7a25690138,0x5c8a63b704291,0xb4c68590a2137,0xc6a5b48390217,
      0xc5b4a39281706,0xc7a5b93602148,0xb49c8a2730615,0xc6a489b531027,0xb38ca91657024,0x5ca872b614093,0xb58c26904a137,0x5cb4a93782160,0x7bc8a62053491,0xc6b9582a30417,
      0xc69a48b052137,0xc5ba479138026,0x7acb850241396,0xc597b483a1206,0x7b9c63a415280,0x6cb945a823071,0x7c9b6a1253480,0xb59ca47280316,0x6cb8a29514370,0x6c98b5a214370,
      0x85cba97340216,0xb5c148a763092,0x9a14250bc3876,0x9a625014bc837,0x792105b8ca346,0xb59076423c8a1,0xa501237b8c694,0x89326410bac57,0x9640132abc875,0xb953740612ca8,
      0xa7410b8532c96,0xa642103c87b95,0xa7032541b8c96,0x95041b62a7c83,0x9625310bc7a84,0xa53276810bc94,0x96130a724bc85,0x9601532a7cb84,0x95012637cab84,0x85013a62b9c74,
      0x86340219abc75,0xc2895b40673a1,0x9726cb4105a83,0xbc582a0364719,0x941c8a6730b52,0x798cb46025a13,0x963bc85210a74,0xb98c5643017a2,0x6ca52b9417830,0xb4697ca150283,
      0xac759b4631208,0x84ca72b630951,0xb579ac4310682,0xab5c670481329,0x8b64105ac7923,0xa75bc18239406,0x97c64b52a3180,0xa95b2c0743618,0x97a6cb3504182,0xb8ca530417692,
      0xbc58a24690137,0xb869c4a253107,0x7c96b45a32801,0x9b4c7a5082316,0xcb59a83174206,0x95c7ba8204361,0xc9a0b56341728,0xa874102c9b536,0x9a704235cb816,0x8a452019bc763,
      0xb97345201ca86,0xa750123c9b864,0xa8634021bc975,0x9753102cba864,0xbc8461a725093,0xa741c9630b852,0x8b6a2c5930174,0xbc458a9302671,0x67c9a3825b140,0xcba5684901237,
      0xcb48a95201673,0xc9a45b7831026,0xba8c732501694,0xc86b915a40372,0xbca5846930217,0xa8b5c69203147,0xc8b4a59273016,0xc6b5a39281704,0xbc496a8135270,0x6acb871329054,
      0xc5b8a39612740,0x9b68c5a324071,0xba839c6572104,0xb95ca83742061,0xcba4768912305,0xba9c743610258,0xa956130bc7824,0xb9753012ca864,0xa864102bc9753,0xcba3479501682,
      0x9a6cb45027831,0xc97b35a248016,0xb78ac56439021,0xac83b56904271,0x9cb746a832015,0x9b5ca76302814,0xb6c95a8347201,0xcba7469820315,0xab79805c12364,0xb975310ca8642,
      0xc7b6a39582140,0xca8b943627105,0xb87ca36590214,0x7bc8961a32540,0x8bc5a94713602,0xb8c7a65490123,0xcab9837261504,0xc8ba456792301,0xacb9478361250,0xc7b9a65483012,
      0xbac9850217364,0x8cba792463015,0x8ca795b340261,0xcab9872465013,0x9c68ab7124305,0xcb86a75942301,0x9c7b8a4256013,0xc8b6a49271503,0xc8ab769345012,0xc78a9b4325601,
      0xcb79a58416302,0xc9b8a67432501,0xc9b7a68452310,0xcab8795642130,0xcb9a876534201,0xcba9876543210]

private def words14 : List ℕ :=
    [0xa02c71d653498b,0x7981403dca562b,0xb65a1924d78c3,0xb312584dc76a9,0xc165289a3d4b7,0xa420361b9d578c,0x89432061cad75b,0x8924137dabc65,0x5b41a90382dc76,0x4801a7923bcd56,
      0xa041352c69b87d,0x1b0586247c3da9,0x95120b73a6d84c,0x9413072cd5b68a,0x975302814bad6c,0x58012ac376bd49,0x5a431208b7cd96,0x2a0561843dcb97,0x190523a46dbc78,0x8340125cbd967a,
      0x6c93a5407218db,0x8059231d76cb4a,0x91860374d5ba2c,0x1a326059cd47b8,0x90654a273b1d8c,0x6384102ca97d5b,0x7301285ab94d6c,0x9315426cab8d7,0xa608419325dc7b,0x90321b5468cd7a,
      0x9107234c68ab5d,0x3a7162405c8bd9,0x290174b35a8cd6,0x701634cb92a85d,0x38642a510dc9b7,0x93146b527adc8,0x805426193acd7b,0x4805123b7ac9d6,0x81325c64bad97,0x7523140bda9c68,
      0xa63c50287941db,0x72a30498c615db,0x48961205bca37d,0x1a54032cb7689d,0x483150ca6bd279,0x39715ba26dc48,0xa43261b8d579c,0x6a215039bd478c,0x15a32047cdb869,0xa73046219c85bd,
      0x4a16025b87d39c,0x810932a46b57cd,0x1a305762d4b98c,0x834210b96a75dc,0x85203761dab49c,0x80429153ac67bd,0x75310296bd84ca,0x29306145dab87c,0x710234b89a56cd,0x913628d750a4bc,
      0x403a9516cb827d,0x5912046a83cd7b,0xa487123c69d5b,0x81203b4a57d6c9,0x852130b974a6cd,0x95263a41c7b8d,0x8013b426c5a7d9,0x42a1053b79c6d8,0x32a41056d7c8b9,0x832195b4a6d7c,
      0x718293a4b5c6d,0x59214037ac8d6b,0x16083492c7ba5d,0x51923076abd4c8,0x50361b27c8d49a,0x290154a368dc7b,0x914852a36cb7d,0x10932b64c85da7,0x73204a1d6895cb,0x1092473b5a8cd6,
      0x3820154ca79b6d,0x1702953b84ca6d,0x803641529cd7ab,0x170329a64cb85d,0x610378429bc5ad,0x73218954acd6b,0x70354182ba96cd,0x128043b5a6c9d7,0x62104b3a8795dc,0x3081652a4bc9d7,
      0x601432b98a75cd,0x3248dab910c567,0x861042a7c359db,0x125b36089ac4d7,0x2680317bad549c,0x2974b1306d85ca,0x19025b438c76ad,0x2931605a7c84bd,0x8031256ad47bc9,0x59216a37cb48d,
      0x3841206c9b57ad,0x753a042169dbc8,0x3a61274b85d9c,0x3804916b27c5ad,0x8230176d5b4a9c,0x8512349d6a7bc,0x81625934ac7bd,0x64019723ca58db,0x32941076d5cb8a,0x61083294ab5cd7,
      0x39215476adb8c,0x2309541c67adb8,0x7145238cab69d,0x87c4a51362b9d,0x327048591dc6ba,0x16b3428ac597d,0x312a0475bc698d,0x29064517a38dbc,0x502a3617c4b98d,0x2801357bc46a9d,
      0x601248a7359bdc,0x209178354ab6cd,0x38014b625c79ad,0x15082493ba7d6c,0x1635b02947c8da,0x149236a5b8c7d,0x618293a4b5c7d,0x60231a7485bd9c,0x349612058ca7db,0x60217349c58bda,
      0x3024a5167b9dc8,0x620134a975d8bc,0x32815694cba7d,0x501328a7649dbc,0x1985372d46abc,0x1485036972abdc,0x162085ca4397db,0x530741892ab6dc,0x2314a576dcb98,0x2718345cb6ad9,
      0x425016783b9cda,0x102964835ba7dc,0x1742a63b85dc9,0x12459637badc8,0x605243c1adb897,0x7213a654c8b9d,0x15280394b76dac,0x4301765289dacb,0x342710895c6dba,0x2604715b38c9ad,
      0x10539264b8a7dc,0x20318495a6b7dc,0x2610549b378adc,0x40152673a98bcd,0x4120568397cdab,0x6301254cb8ad79,0x53028416ac79bd,0x1247583ad6b9c,0x203154a687bd9c,0x425103678cd9ab,
      0x402613859a7bdc,0x403172659ca8bd,0x20516374a8c9db,0x3104528679cabd,0x201653748cb9da,0x105327468ba9dc,0x302174568cb9ad,0x10235486a7c9db,0x21043756a98cbd,0x13245768a9cbd,
      0x123456789abcd,0x8729b5d6104a3c,0x1b65d8a0243c79,0x4b639d82a105c7,0x194b6d8023a5c7,0x7429b6d3018a5c,0x7832bad450169c,0x723b6ad501849c,0x6538b9d4021a7c,0x5194b7d2083a6c,
      0x245a9cd103876b,0x3176abd204589c,0x13579bd02468ac,0x3d46b9802c15a7,0x951d8b24730c6a,0x9837bd465120ac,0x72a6db405193c8,0x726dab04315c89,0x4397db152086ca,0x3579bd012468ac,
      0x85a79dc213640b,0x753dacb4012968,0x8346bdc701259a,0x53a7cd921064b8,0x645bdac1302897,0x3487bcd12056a9,0x2468acd103579b,0xb89ad17265403c,0x85abd13426097c,0x957bd2106843ac,
      0x698cd0254137ba,0x358bd1960247ac,0x793ad8c610425b,0x83a7d6c521094b,0x763bcda4205198,0x53a7d9c024186b,0x3579dac102468b,0x7a86cd9231405b,0x497dca061325b8,0x58a9dc0431627b,
      0x487cda312065b9,0x468adc0321579b,0x487bcd910325a6,0x6489bdc132075a,0x765cbda1340298,0x376abcd1204598,0x3579bdc120468a,0xb48d506179a32c,0x78dc36a52401b9,0x629c4073ad518b,
      0x69bd34517028ac,0x369c0247ad158b,0x87ad6439c1205b,0x57dc246ab01398,0x47ad3169c2058b,0xa59d64c708321b,0x65ad79c041328b,0x37ac69d051248b,0xa97c8d3140265b,0x57dbac23160498,
      0x57ac9d0321468b,0x785cbad0234619,0x65d8cb932041a7,0x469d8bc231057a,0x7a9dc63014285b,0x87adc34015629b,0x58adc73204169b,0x958cd647b3210a,0x56bda429c30178,0x369cd258b0147a,
      0x946bd7c813025a,0x496bc8d371205a,0x468db9c321057a,0x869cdb4321507a,0x47dbca50213689,0x579bcd4230168a,0x768cabd4302519,0x65bacd81432097,0x468acdb3021579,0x9dc602154738ba,
      0x96b0243d7c185a,0x94c12870a5d63b,0x75b2104a8cd639,0x8bd34276a0519c,0x49c0516ad2738b,0x59c40127ad836b,0x58b12069cd347a,0x69c310527bd48a,0x37b048c159d26a,0x47b02159d8c36a,
      0x58b312079dc46a,0x47a21058cbd369,0xa8c961d237540b,0x7ac549d601328b,0x89d7ac3541062b,0x69c4bd1735028a,0x85c96bd321740a,0x59c38bd047216a,0x98d7c21a06345b,0x79cad34165028b,
      0x94d3b8c506172a,0x58c7b9d034216a,0x98d7bc4250631a,0x68b9cd3405217a,0x86b7adc2035419,0x58a7cdb1204369,0x79cd801b32564a,0x8adc647130259b,0x47ac1058bd3269,0x96bd2854c1730a,
      0x68dc451ab23079,0x67bc28d519304a,0x69bd58c423017a,0x86cabd52147039,0x69cd8b0132457a,0x78cd6ab0123549,0x57ab8cd2401369,0x6a9db241c50387,0x59cbd37260418a,0x76bdc438a01259,
      0x58adc427b03169,0x68dac7b3421509,0x58dca7b1043269,0x87acbd25061439,0x68cdab10453279,0x67ba9cd4025138,0x579bacd0342168,0xbd23165a40879c,0x9c42037ad6518b,0x9c107342ad658b,
      0x8b214039cd657a,0x9c2017483ad56b,0x7b04251ad8c369,0x8b146032acd579,0x7a340218cbd569,0x9c12834507ad6b,0x7b1028c3459d6a,0x7b10354ac28d69,0x7a153062db9c48,0x5a0137c26b8d49,
      0x6a124308cd7b59,0x8a2530461bcd79,0x6a0318c247bd59,0x6a324017b8cd59,0x5a1026847dcb39,0x592016b37acd48,0x69430127adcb58,0x9d5a768c01243b,0x6b13ad58029c47,0x3adb52917c6408,
      0x6a18d3b4507c29,0x7c4a8d6102395b,0x9d548c137b026a,0x9c548d7b21306a,0x9d568bc240137a,0x4c3795bd62a018,0x8d96c17b45203a,0x8d57c46b31a209,0x6d58b9c130742a,0x8c69bd4072315a,
      0x8d57ab6c023149,0x8a74dbc6351029,0x9c4d2378560a1b,0x7c5a02139d6b48,0x9b5d8723c6410a,0x9d7c468b30125a,0x9d5c82b403671a,0x7d8b46c3a15029,0x9c8d7b3045126a,0x8d7a6c514b2039,
      0x8d7a5c6b203149,0x7d6c4a5b290318,0x6d5c4b3a291807,0x7c5a8db0321649,0x9b4cd75168203a,0x8d6ca452b71309,0x8c7da46b531029,0x8d5ca6b2347109,0x7d6bc594a12308,0x8b6cad24731059,
      0x5b9acd38142607,0x7d5acb91643028,0x9cb340172d685a,0x6ca21407db8359,0x79b12503adc648,0x68b10249acd537,0x9db5284c70163a,0x9cb368d401257a,0x9dc76b5380142a,0x8da47c536b2109,
      0x7cd58b4a316209,0x6cd75ba4281309,0x7db46c935a2108,0x9cb7d52138046a,0x8da5b76c130429,0x7db6c53a419208,0x8da5c6b7102349,0x8ba7dc12054639,0x5b96cd4a137208,0x6cd5b94a238017,
      0x7dc6ba92054138,0x9cdb641370825a,0x7bad5382c40619,0x8bdc236a750149,0x7cdb436a912058,0x8dac56b0147239,0x5d9c74a1b63208,0x7bac5d19463028,0x7db96c325a0148,0x6dab793c425018,
      0x6c8d4b593a1027,0x7dba59c6341028,0x6db93c841a5207,0x8badc102753469,0x7d9ca651b24308,0x7dcb965a120438,0x6cda854b901327,0x7cd9a4b3152608,0x6db9a5c4823017,0x7bacd902631548,
      0x6da9cb38240517,0x68c9dab3150427,0xd297613054c8ab,0xc015247d9683ba,0xb026751dc348a9,0xb310527cd4986a,0x6c1803274bd9a5,0xb031854d2c796a,0xb0341295dc867a,0x87531209bad6c4,
      0xc51326904bda87,0xb0231c4765da89,0xb631204d75c98a,0xb4385210d7c96a,0xa137250bc4d869,0xb61072349dc85a,0x86120ca349db57,0xa620431b9cd758,0xa4127603bcd598,0x9015243cabd786,
      0xc8915672403dba,0x9802614dc37ab5,0xb0721354d6ac89,0xa240371db65c98,0xb39460217c8d5a,0x9073241a5dbc68,0xa2013749cd6b58,0x9354201dba6c78,0xb049168325cd7a,0x872109b453cda6,
      0x9703145b82cad6,0x680193427dabc5,0x9321507db4ca68,0xa35612480bcd97,0x92041a736bcd58,0x9406132d5abc87,0x671203a5b9c8d4,0x6712304d8a9bc5,0xc5843702b619da,0xb25304c97816da,
      0xb602548d7139ca,0xb1587024d369ca,0xa501b723c864d9,0xa51402b6c738d9,0xa372105bc894d6,0xb54271903d68ca,0xa35210c46b97d8,0x910a25b36c48d7,0xa541023c6b98d7,0xa2135406bc98d7,
      0x920416c3ba57d8,0x9512306bca84d7,0xb560149723d8ca,0x70843b195cd2a6,0xa07341c296b5d8,0x5081472ac96bd3,0x93041b5a62c8d7,0x9210c586b3a4d7,0x9302a514b7d6c8,0x921083b4a5c6d7,
      0x8013a295b4c7d6,0x708192a3b4c5d6,0x9430521cd7a6b8,0xa05429813db6c7,0x92503c461ad7b8,0x920751b43ad6c8,0x9021573c4ba6d8,0x8104293a5cb6d7,0x90735214dab8c6,0x61842093a7bcd5,
      0x82640139cdb7a5,0xb2903461875dca,0xa56103c8742bd9,0xa503246b719cd8,0x926b4310a57dc8,0x9510a632c74bd8,0x915302a7d46bc8,0x9041623da85cb7,0x8023914ba56dc7,0xa16503892d4cb7,
      0x940612a73c5bd8,0x803a14b27c59d6,0x9160524d3b8ac7,0x96315402ac7bd8,0x810642b3c95ad7,0x703914b28c5ad6,0x80312469cb5da7,0xa038245716dcb9,0x91304c2567dab8,0x903482b156cad7,
      0x81204b9635cda7,0x9321860a54cbd7,0x8310296a54dcb7,0x94503712c6bad8,0x8014a235c69bd7,0x842301b6a5c9d7,0x702184b395dac6,0x8054132ab79cd6,0x70128359c4bad6,0x947056132abdc8,
      0x643109a72cbd85,0x835210947dcba6,0x72301b9458dca6,0x8124056d3cba97,0x7014392c58bad6,0x80214653badc97,0x730421a5cd89b6,0x7012453da9c8b6,0xb26d37a904c158,0xa483d6b2170c59,
      0xb7516d9a3204c8,0x8315cd96204ba7,0xb849d536a721c0,0xa46db913025c78,0xb852da716340c9,0x94b6d80231a5c7,0x845dca701239b6,0x5ab8dc31427690,0x946cda80132b57,0x64ca9bd3027185,
      0x754adc832019b6,0x7b9d401625a8c3,0xb63da5807241c9,0xb498d7c536012a,0xa39c8d562017b4,0xb679cd0145328a,0x958cda032146b7,0xd867bac2054139,0x965cdb830412a7,0xc74d053968a12b,
      0xc62a307d84b519,0xa8cd74350621b9,0x92c650a3d871b4,0x94c6102a8d73b5,0x5dc714b9602a83,0xa6d9415c8203b7,0xd96b85c071234a,0xa6c81d935420b7,0x98d7c64a1023b5,0xa6d9c8312045b7,
      0x97d6b83c5012a4,0x94d8b62c7301a5,0x86b5dca7023194,0x85d7bc930412a6,0xd49cb20875316a,0x97dca1356204b8,0x5dba24c7813960,0x94db682c7031a5,0x96cd8b732541a0,0x85cb7d930142a6,
      0xc49bad37602158,0x96bdc8102354a7,0xc75d9a63b04218,0x84dab63c721095,0x78cbad52064391,0x75dbc9a2014386,0xc7d1324b90586a,0x8c70263ad915b4,0x8b519302cd76a4,0x69a30217cbd584,
      0xc5a026173d8b49,0xb491702c5d6a38,0xa6823410dcb957,0xa570321cbd9846,0x6dc94b325780a1,0xb9d86c3047215a,0xc4adb960137825,0xc4b1da58273609,0xc5a3710d8b4926,0xa5b4d2c8371609,
      0xc5dba948032716,0x97c5bad2640138,0x9bcd43582016a7,0xb5a7120c8d9436,0x8cd657ab143290,0xa4d98b713c5206,0xa7db6c82340519,0xd69c7a45b23018,0x95db6ca3107428,0xa8bcd520637149,
      0xd7cba632945108,0xa69cb3d7254108,0x96cdba17205438,0xb69dc843a15027,0x86b9dac4125307,0xab2d0c53698174,0xba03425dc17689,0xc8209376da41b5,0x8b512069dca437,0x9c205361abd847,
      0x8b415029dac637,0xb8025314cd97a6,0xa625013bdc8794,0xca30274185db69,0x98015ab327cd46,0x8a36210bc59d47,0x8b120546ac9d37,0x9735210db8ca46,0xa91620345dbc87,0x7a2019b348cd56,
      0x7a315209b8cd46,0xa8215043cdb967,0x7812340c9dba65,0xca306172845db9,0xb842051c963da7,0xb8250143c96da7,0xa712350db84c96,0xb84560321dac97,0xa631204d8b9c75,0x97061254adcb83,
      0x9516230bad7c84,0x8412670cdb9a53,0xa7042b9153cd86,0xa734102c86db95,0xa7216035b8cd94,0x9641302ca8db75,0xa85604123dbc97,0x861209a43cdb75,0x9613204b7adc85,0x97201463dabc85,
      0x8603214bd9ac75,0xd4869ac27305b1,0x7b159d3a048c26,0xb7259da6104c83,0x9613dc8502ba74,0x981db76240ca35,0xa618db47502c93,0xcd295ab8014367,0xa637cd95120b84,0xd947ca851603b2,
      0xb75da832014c96,0xd597c486b203a1,0xa62d951c840b73,0xdc25ba79041368,0xa63d8c95201b74,0xcd5269a7b31048,0x974bcd63102a85,0xd835cab7102496,0x963cdb85201a74,0x7dba315960c842,
      0xd94b82c73061a5,0xdb3ca289167054,0xc97b4d586201a3,0xcd7695ba230148,0xba86cd53712049,0xcd769b543a2108,0xda3b97c5180264,0xa76bcd93051284,0xdc5689ba204137,0x986cd12a3b4057,
      0x6c728309da4b51,0x9c671340ad8b25,0x9b46021acd7835,0xad8c2547b03169,0x8c694d3b521a07,0x8d76ba31c05942,0xac5d93b4720816,0xc8a75db4631290,0xb97d5a3c162048,0xad589c436b0127,
      0xcd7b4951a36208,0xc7d4b3a5906281,0x8d5b4c3a172906,0x8d5c4b3a291706,0xdc697ba3041258,0xcd5b69a3814027,0x6ca9bd45172803,0x9dc8602a541b73,0xc6bd723a840195,0x7bd86c24950a13,
      0xd79c64b53a2081,0x5d89a6b0c21734,0xd5cab948260371,0xc7db6a94205381,0xcd59b38a147026,0xc6d9a830b24571,0xc7dba624950183,0xd5cb9738a02164,0xcd5a9b34781206,0xcd6b895a124307,
      0x7cad596b341802,0x6ad9b7c1243805,0x7dac96b3521804,0xcd579a8b014326,0xcd620b1539a784,0xc738510da69b42,0xc8402197da5b63,0xb940621cda5783,0xc8a453012d9b67,0x9670421bcad835,
      0xb7852031cd9a64,0xa671023dcb8945,0xc970a45213db86,0xb8520c9631da74,0xb852013d96ca74,0xb8401265cad973,0xa752301bc8d964,0xb97245310cda86,0xa7410c852bd963,0xa751023b8dc964,
      0xa8624301bdc975,0x9750132adcb864,0xca589d64172b30,0xa742db9501c863,0x9d63acb0712854,0xd75b9ca3416802,0xcd89b7261304a5,0xdb85c374a16290,0xcda63b79251408,0x5dcb978016a423,
      0x8db65c941a2307,0xda67b9c4531280,0xdac98762150b34,0x9c68310ad7b542,0xd95cb4a3267180,0x9d78c56b43a012,0x9bd5a7c0624138,0xc948dba5126073,0xc9b3d71a854026,0x7acd649b518230,
      0x9da58b6c203417,0xda6c95b3482071,0x9bc6da84210357,0xb9d4a8c3570126,0xdbc5a789031426,0xcb7684013d9a25,0xb769210d8ca435,0xca762410db9835,0xb973410dca8562,0xca8536021db974,
      0xb864130dac9752,0xb9750134cda862,0xa864210dbc9753,0xda983c1672b045,0xdac758b3421690,0xcd783ab5610924,0x8dca46920b3157,0x9bcd45a7810326,0xb78cda56019324,0x89dbc7635a1402,
      0xdc97a436b10582,0xad789c624b5013,0xc8a7db32569104,0x9cad76528b4310,0x9c7d3b6a152804,0xd8c5b4a3927160,0xdc7b69a3405812,0xcd8a49b2157036,0x9bdc5a74280316,0xbd7c5984a10326,
      0xdc6b9a57304812,0x8dbc7a56392104,0xda68bc93451720,0xb9cda250473816,0xc976301dba8542,0xca864130db9752,0xb975310cda8642,0x97dc865ba42130,0xbc7ad426389015,0xcdab9538427106,
      0xcdb76a92534801,0xb98ac5d1602437,0xcd7b8a64219530,0xcba7d289435106,0xbd7ac639518402,0x9cbd7684a20513,0xdca764589b3012,0xca86420db97531,0xdcb9a465832170,0xcbd87a31649205,
      0xa9cd658b413720,0xdab859c3641720,0xbcd58a37926401,0x9c8d6a3b172504,0x9d8c6b5a472301,0xdbc8597a421603,0xdb7ca496382051,0xcb7da956380412,0xacd798b0321546,0xcdb89a72650143,
      0xbcd8a479250631,0xc8dab579234610,0xbdca7586093214,0xda9c74b6385021,0xbc7d985a340612,0xd9c8b7a5634201,0xadc89b46723510,0xd89abc65370142,0xdbac9876415203,0xdca78b96431502,
      0xdac8b695742310,0xcda9b687425301,0xcdb9a785634201,0xdcba9876543210]

private def words15 : List ℕ :=
    [0x2685d743ca1b90e,0xc0a1357d2b4698e,0x93c07426aed185b,0x75834019daeb62c,0xc371025bad8946e,0xc214635e7da89b,0xc142369aed75b8,0x17b362049dec8a5,0xb942073618de5ac,0x491087a52dcb63e,
      0x7a04362dc19b85e,0xa153802be4c796d,0xa610342be8c795d,0xb52038146ec97ad,0x1b3052c497de6a8,0xa312064c7eb895d,0x7963421d8aebc5,0x39670124abec8d5,0xb197480d625e3ac,0xa109263d57cb84e,
      0x38a4c10279b6ed5,0x2b137049dc68e5a,0xa054716c2e3d89b,0x75201c398a6be4d,0xa6321047ec9b85d,0x3a245106cde9b87,0xc467391285edba,0x85127c693bdae4,0xa312480b75cd96e,0x95127403ceab86d,
      0x56109328ca7db4e,0xa52341069dbc87e,0xa4126c537bde89,0x9213075d4bca86e,0x5a2104837edbc69,0x49012357cdeab68,0xc1039b765428ead,0x5c0126ad4379be8,0x1c059742da6b8e3,0x2c3695107e48bda,
      0xa031c472d586e9b,0x2b30175d4c698ea,0x9702145cab36d8e,0x50841da26b79c3e,0xa50823b71c64e9d,0x901b23c47d58e6a,0x730c29184ae6d5b,0xa3427015dc69b8e,0x921340b7ca65e8d,0x9214630acd57b8e,
      0x5a2b01c3749d8e6,0xa0632c1754d8e9b,0x4b021a7d359c8e6,0x8504193ac2e7b6d,0x92106b3a48d7e5c,0x83b21540a6d9c7e,0x8031b592c6a4e7d,0x942130b5a8d6e7c,0x19204b3a5c7d6e8,0x708192a3b4c5d6e,
      0x5a234108db7e6c9,0x9461503a2de8b7c,0xa4712c593de8b6,0xa43821d76bc5e9,0x2a634105d9bc8e7,0x390124c6a5bd7e8,0x847521039dbea6c,0x4901235b7adc6e8,0x8423016cabe597d,0x721ab05cd64893e,
      0xb13642c87a5de9,0x9043a12d685bc7e,0x4b7132065d89eca,0xa123b465c87ed9,0x913054c2b76ae8d,0x1a034827ed56cb9,0x19026b43ad58ce7,0xa07634285e1bc9d,0xa15237d46b8ce9,0x810923b54c6ae7d,
      0x9241705b6c3da8e,0x91286035ba4cd7e,0x804253a1c97bd6e,0x701824b39c5ae6d,0x19460235cbe8da7,0xa506438291dec7b,0x4a0526b1937edc8,0x930421d765ace8b,0x82014c9357eda6b,0x61047b293c8ed5a,
      0x8150492b36cae7d,0x7421c05398bae6d,0x732084c1a5d9b6e,0x3924017d6b5cae8,0x72019385b4ade6c,0x8410263dc5ab97e,0x18043925bc6ade7,0x581240d37eb9ca6,0x390516a284cbde7,0x812035a46e9cd7b,
      0x712048c359bde6a,0x19403257e6cbad8,0x7201583a4dc9b6e,0x864052139bacd7e,0x73041295a8dbe6c,0x18452603bacd9e7,0x65c30db91ea4287,0x9a40153bc7628de,0x801b235e964c7da,0x2913640acbd785e,
      0x3401b8ce6a752d9,0x5b290147c6e3a8d,0x6c285413adeb97,0x9421063bed578ac,0x1c762385b04da9e,0x7a1208d346ce59b,0x4b139076c2ae58d,0x40b17a5286c3de9,0x610a4823b7ce5d9,0x39625017bdca84e,
      0x52c403b1a89ed76,0x290176a35bde48c,0x9253601b4ad87ce,0x96013245cae78bd,0x81024b539ae76cd,0x1a673245becd98,0x9174e023d65c8ba,0x3c41792ae65bd8,0x2a4931078e5bd6c,0x9251037bc68a4ed,
      0xa05274863d1c9eb,0x19382604cbd7e5a,0x75b401328ade6c9,0x462801397edcb5a,0x4b53a921086ce7d,0xa2314b5876cd9e,0x6a231057c48bd9e,0x59072143ae6cd8b,0x72180c35a4db6e9,0x19502734ad6ec8b,
      0x945631207ecb8da,0x6021b9743da85ce,0x710342c86db95ea,0x84635912beca7d,0x3192045a76cbed8,0x486231059ebdc7a,0xa9b805246317ced,0x2a17035b9d846ce,0x41b305782dca69e,0x941203ab5786dce,
      0x608d5213b4ce97a,0x9120c346d587eba,0x932014b5c876dae,0x360c4218a9de57b,0x943162adc578be,0x4962b031a5c78ed,0x681350bd2794cea,0x610b42c73d85ea9,0x10b432769d8c5ae,0x704312c89a65edb,
      0x90167342eb58dac,0x76219834cba5de,0x1932504c7ab68de,0x5961243edbc78a,0x7204139a8d65bec,0xa803276145c9bed,0x41506d2978e3cab,0x931084c672e5dba,0x9025743b16e8dac,0x42b3168c5e79da,
      0x953214ad87c6be,0x81927053e4c6bad,0x81029354b6d7cae,0x82510a37d6b4ce9,0x804312a795c6edb,0x419083b2a5d7c6e,0x5192a3b4c6d7e8,0x4583102c9bd7a6e,0x13a2567d4cb8e9,0x48213059cb7a6ed,
      0x384025c71dba6e9,0x63180942a7d5bec,0x201b85436da7ce9,0x501672893ca4ebd,0x8052614c39a7bed,0x2490137a5b6ec8d,0x2815304ca79b6de,0x420931a65cb7ed8,0x534a1620e97dcb8,0x7201a563d894ebc,
      0x72301a46c9b58ed,0x620178439bd5ace,0x518340a296ceb7d,0x170328594bda6ce,0x70314528d9c6bea,0x4281063a5d9cb7e,0x37250148adeb69c,0x70b4128e653a9dc,0x180563d92c74eba,0x8613b029754deac,
      0x8510249c736baed,0x18354c20da76be9,0x3402781a9b5dec6,0x3901524c8b76eda,0x7213a84d965ceb,0x71309258c46edba,0x18504329ad76bce,0x3402b8d1765e9ca,0x305b41927ea8d6c,0x1802b34c57d69ea,
      0x9312857a6b4dce,0x21094365dab7c8e,0x695013247da8bec,0x102734ac85bd96e,0x504a23918b7ce6d,0x602815a37b4cd9e,0x5182034a6ebc79d,0x149235a86dcb7e,0x601423a9785bced,0x29076d48153bcea,
      0x36240785b1ac9de,0x52a01483c769dbe,0x714028a563dbce9,0x19746302c85daeb,0x7153082a469ebdc,0x34a12687ed59bc,0x23410b7568cdea9,0x296507143e8abcd,0x18026a357c49deb,0x1290734d58c6eab,
      0x73601295c48dbae,0x7321a485c6e9db,0x617293a4c5d8eb,0x5103276b849edca,0x310927c645ba8ed,0x239164a58bd7ce,0x6132075ac489bde,0x32750148d9c6abe,0x51208367b49cdae,0x12493567bdac8e,
      0x816205347ba9dec,0x24a1675c389deb,0x4318576c2eab9d,0x210953b74c86dea,0x403127c8569edab,0x139086257e4bdca,0x6042371b5ac9e8d,0x3812576ab4d9ec,0x5017238649dbaec,0x210865349ad7ceb,
      0x675024318ac9deb,0x3029614b758daec,0x1084275963cbaed,0x1370258b46adc9e,0x4613207d5a9bce8,0x2015936a47b8ecd,0x250139764a8bedc,0x20518394a6c7dbe,0x260315794b8dcae,0x301526a48b7dc9e,
      0x32157a468bec9d,0x64025319dacb78e,0x23148a659c7bed,0x51320a4789e6dbc,0x401358267c9bade,0x4538126a7ebc9d,0x230561974db8eca,0x12038645c79bdae,0x3051728496abcde,0x2013745a86cb9ed,
      0x432105986b7dace,0x41362795ba8ecd,0x1430257a689dcbe,0x20315467a8b9ced,0x134258679bdace,0x103246587a9bdce,0x123456789abcde,0xab754ed0691328c,0xa62c97e0451b83d,0x5b487de029316ca,
      0x2a4c7e90153b6d8,0x843cb7e50129a6d,0xa8297ed156034bc,0x63a98ce021574bd,0x42896cea01735bd,0x62a4c9e15083b7d,0x536ae8d10249c7b,0x416a8ec230597db,0x2468ace103579bd,0xc8957ea24b6301d,
      0xa19e8d254703b6c,0x9475ce0b18263ad,0x53c7ea28410b6d9,0x876ecb150243da9,0x487cbe2053169ad,0x468ace0231579bd,0xab486ed3790251c,0x586deac03142b97,0x86d7ecb4021539a,0x6289ecd350174ba,
      0x736cade5402198b,0x548adec0321769b,0x3579bde012468ac,0x9b8ad72e134650c,0x92bce6134570a8d,0xa76ec08913452db,0x67bde420a13598c,0x48ace56201379bd,0x49d7e38c6b2150a,0x62b8e51a7d3094c,
      0x5ab9e1847d0326c,0x54ace1397d0286b,0x258be147ad0369c,0xb867e9d1a53402c,0x64b9e8d73102a5c,0x478bcde5160329a,0x649adbe2530187c,0x268adbe3041579c,0xb976ed04a18532c,0x74bade25913086c,
      0x968cde7534201ab,0x698edc3402517ab,0x479bde1530268ac,0x978adce5042136b,0x75a9ecd0243186b,0x597dceb1432608a,0x569bced3024178a,0x468adec2310579b,0x854cdb37a6e1029,0x58ad03169be472c,
      0x6bad7215e43098c,0x26d803b49ea15c7,0x8ace612073459bd,0x47ad2058be3169c,0x47ad01258be369c,0x369c0147aed258b,0xb86d29e3571a04c,0x84ca3de150762b9,0x37ad8be6042159c,0xba5e9d08136274c,
      0x58adbe72634019c,0x48bead05326179c,0x9a6e7cd0814523b,0x76c9eda352041b8,0x579caed3201468b,0xb78de92436a510c,0x97edb45612830ca,0x79bed42136508ac,0x47ead23b9c01586,0x76eda524c9013b8,
      0x469de317cb2058a,0x8a9ec6d0342175b,0x76ade9c3205418b,0x47ade9c5012368b,0xa98dec04651723b,0x7a9dce20615348b,0x68aced35104279b,0x987cedb5123640a,0x749cbde6510238a,0x579edcb0231468a,
      0x7ec60d2845931ba,0x78d15029ae3c46b,0xa4d67210c5e983b,0x85c3401a9ed672b,0xa4d516370b8e92c,0x75c123098ead64b,0x86c42015a9de73b,0x74b50218aced639,0x9ce2a10476583bd,0x7ad20538be4169c,
      0x39d602b54ae817c,0x68c03219aed457b,0x59c014a387de26b,0x57b21309de8c46a,0x69c324108ade57b,0x58b302169ced47a,0x9ae6b578d23014c,0x8be4357ad10269c,0xb9e825d0a67314c,0x47da36e902b815c,
      0xa9e678d524c310b,0x6ae359d148c027b,0x5be8cd2714a3069,0x7ad59eb1462308c,0xa7e84c61d53920b,0x59e6ad38c10427b,0x97e84d63c51b20a,0x49e38d27c16b05a,0x65d98ceb321704a,0x5ac89ed2017346b,
      0xb8e7da31564092c,0x8bead032567419c,0xa7c4e8593d6120b,0x5ac8e3917d2406b,0xa6e8c953d70412b,0x69dae258c30147b,0x3cea98d40b25176,0x69c8ead1524037b,0xa5d9ec47260381b,0x6ac9ed51704328b,
      0x69d7eb58c31240a,0x59e7cb48d12036a,0x97c8bed6205431a,0x68b9ced2453107a,0x8ace795d132406b,0x5ca81046edb3297,0x9bed180735246ac,0x57bd10298ce436a,0x69ed7358ca1240b,0x7aed5169c23048b,
      0x58aec6db2371049,0x79dc5ae1620348b,0x97eb86d435c012a,0x59ec48d237b016a,0xa8ce5d31047962b,0x79ecad26140358b,0x97ec4b85d03162a,0x59eb7c48d21036a,0x98dc7be2345016a,0x68ec9db4012357a,
      0xa9ced603215874b,0x8aced150623479b,0x79ebd3185c2064a,0x68cde145ba02379,0x6eadb31c9452078,0x69dec258b13047a,0x86bed735ac42109,0x58dce247ab01369,0x98edb6c7021453a,0x49bde7c5081326a,
      0x98bdce34521076a,0x79bced31025468a,0x5eb9ac2d7314086,0x58dabe47c021369,0x78daecb42601359,0x68adbec32405179,0xce1b632540978ad,0xad21073be46895c,0xad410326be5879c,0x8b103569de24c7a,
      0xad1063547be289c,0x7c26013ad9e485b,0x9c405123bde876a,0x8b123409ced567a,0xad08235641be79c,0x8c3209d451ae76b,0x6c13a029e78d54b,0x6c1203578d9ea4b,0x6b432017ce8d95a,0x9c3251670bde48a,
      0x7b0158d249ce36a,0x6b204319e8cd75a,0x8b1402369ced57a,0x7a103428bedc569,0xac432571086de9b,0x8c301249d56ae7b,0x8c423015ae6bd79,0x7b123509dc48e6a,0x8b5421036de9c7a,0x5b381206eac7d49,
      0x7a543210ced8b69,0x6a401328bec7d59,0x9c37205146ade8b,0x79021bc543dea68,0x7b013249c58de6a,0x7b1452039d8ec6a,0x6a103428cd7be59,0x8b51406239ecd7a,0x6a1038b247ecd59,0x6a342108e7dcb59,
      0x7a5042138edbc69,0x69410237acbde58,0x9d8a6be2317540c,0x6c49e8b20137d5a,0xbea69d53712804c,0xac867de9321045b,0x9db5e7130a2864c,0x8d36b109e57c24a,0x9c3ae8527d6014b,0x8c97e5da216403b,
      0x9e76d8c14b5203a,0x9d73ce64a81520b,0x8b64dce9573102a,0x8e7cb9145623d0a,0x7b6c0328d9e145a,0x8d6a41023be7c59,0x6c4a1028e7d5b39,0xae6d95c2380714b,0xad6c9e04873125b,0x6d4b2907e5c3a18,
      0x9b8c7de4012653a,0xac9de632107458b,0x4ec9b3da7810625,0x9e8cb3d6157420a,0x8e7ac5d63b41029,0x9c6bed57328401a,0x8a6ecdb71503249,0xbed96042a17358c,0x7cb15049de2836a,0x8db403219ec567a,
      0x7ba20318ced5649,0x8db2631409ec57a,0x69c41027adbe538,0x7ca532108deb649,0x6b942107edca538,0xade96874c12053b,0xadc679e5401238b,0x8ce769d254b130a,0x9dea7c32851460b,0x8be69d75c23014a,
      0x8ae73d62c51b409,0x9db58ce3620417a,0x8ed57ac263b0419,0xadc7e328540196b,0x6cb29407de3a518,0x9eb8d4376c1025a,0x9ed4b873c25160a,0x9eb6d7c8024135a,0x8de6b7c35a02149,0x7de8bc06932154a,
      0x7be3ac48d265019,0x7ed6cb52a419308,0x8be6adc14723509,0xaced4253679081b,0x6a9c1037ebd2548,0x8bec4579d32160a,0x9bce78d4560132a,0x8ecd67b253a1409,0x9dbc1e67384250a,0x8edb5c36a710249,
      0x8aed4cb07265319,0x7ced6ab45293018,0x9debc516382047a,0x8ebcd4753a16029,0x7beca863d250419,0x7eadc3659b21408,0x8cabd7e62503149,0x7db9e2a54c06318,0x8eadcb362014579,0x6cad8e4b9213057,
      0x7dea9bc40531628,0x67a95b3821d0ce4,0xd1324708ea56b9c,0xc147532d0e6a89b,0xb5913270ecad468,0xba13689024ed5c7,0xc5602d7814eb93a,0xb3506812cde49a7,0xc23061a74de958b,0xb0563218dce7a94,
      0x5d6302c1b897ea4,0xc3401298ea5d76b,0xc170a5264e3d8b9,0xb7120534cd9e86a,0xc930851642eda7b,0xb0341c2587de6a9,0x86a0321497edcb5,0xb38012745cdea96,0xa1320764ebdc589,0xd28c1a673590e4b,
      0xc16520d89743eab,0xc106325bd849e7a,0xb024c156d389e7a,0xc24386710eb5d9a,0xb10354d82c76e9a,0xa02b14c36d58e79,0xb6243170de85c9a,0x8c072b56139ead4,0xb1603c4925e8da7,0xb01432d876c5e9a,
      0x6a071324bc9d8e5,0xb74206531ec9d8a,0xa16203c48be7d59,0xa0314725bdc6e89,0xc24a1376980de5b,0xb23501d4697ce8a,0xb4632710c58dea9,0xa014c236d57be89,0xb42501763c8ed9a,0xa25601b47d3ec89,
      0xa0581324db7ec69,0xb807431526edca9,0xa6120d7453ebc89,0xa53021c648bed79,0x90412ba563dec78,0xa3071254c6bde89,0x986105234cebda7,0x904612b35adec78,0x94315620eadcb78,0xb5d021ca78349e6,
      0xc1402a35db978e6,0xc145b8206e397da,0xb6137024ed859ca,0xc871305246e9adb,0xb0471d3692e58ca,0xb5802431e6c7ad9,0xa1025c34b7d68e9,0xb45372019de86ca,0xa7451032edc96b8,0xb687031e452c9da,
      0xa021386be54c7d9,0xb190356a2e7d4c8,0xa5634021ec8d7b9,0xb176325940de8ca,0x95032ab147ce6d8,0xa2415630b8dc7e9,0x91260a53b4ec7d8,0xa64108253dbc7e9,0x91032745edac6b8,0xc80ba2147563de9,
      0xb35041c89672eda,0xb3489201d65aec7,0x9302c714da56eb8,0xb34627180e95dca,0xa16034d27c59eb8,0x902b14c36d57ea8,0xa2410873bd65ec9,0x9410a562bd73ce8,0xb3012765a8c4de9,0xa0257d1368e4cb9,
      0xa37015b482c6ed9,0xa2183460d5e9bc7,0x91026c34b7e5ad8,0xa04283715eb6cd9,0x934210d56ac7eb8,0x730951a82bc4de6,0x90241763adb5ce8,0xb2539801647cdea,0xa01543c7286bed9,0xa6241850e73bcd9,
      0x8203a41db56ec97,0xa61048523d7bec9,0x820573b41eacd96,0x95173420ac6deb8,0x8320b541da69ec7,0x91732b0546edca8,0x90524c1736deba8,0x912340d865cbea7,0x81205b9436dcae7,0x85034912b6ceda7,
      0x81320946c5bead7,0x903726154dcaeb8,0x720514bc3a98ed6,0x860453219aedcb7,0xb1ae87c902d3564,0xc236e9ab105d847,0x6a37bed520189c4,0x8642deb7031ac95,0xc85937eb40621da,0xa52c74e910b63d8,
      0x9415ced8302b6a7,0x81a3c5e7092b4d6,0xa1736de90524bc8,0x831a5de72094cb6,0x8435ebc7021d9a6,0xd7965be3a24108c,0xb297d5e63081c4a,0x924edb8c31056a7,0xa573de904261bc8,0x57ab9de241836c0,
      0xb375dea90241c68,0xb7962eda43501c8,0x9546ced80213ab7,0x574cd896e210ba3,0xc49e7b860123d5a,0xb947ed5026831ca,0xa5c7e920413b6d8,0x967dec510234ba8,0xe3b47cad0916258,0xb36d7e9a1205c48,
      0xb765d9ea24310c8,0x92b4e7d8150a3c6,0x825adec714039b6,0xe9768cda105234b,0xb36eda825014c97,0x96b7eda453021c8,0x943dec758021ba6,0x87a9edc450136b2,0xa54ced891230b67,0xa765edc910234b8,
      0x845aecd732019b6,0xeab4d085271693c,0xc98eb53421067da,0x7a3ed582c9460b1,0x974de362bc150a8,0xe597c8ad341260b,0x94bd8ae712305c6,0xb74d9e82a0361c5,0xa74c9ed035162b8,0x96eb8dc345027a1,
      0xa65d9ce812430b7,0xd29aec38751046b,0xa67ce912d0345b8,0xe698cd347b5210a,0xa65ec941d8230b7,0xe697cb3d184052a,0xa64de8c901523b7,0x5a7edc9820461b3,0xa67ced9042135b8,0xb786dcea5231049,
      0x956edcb842130a7,0xd38b5a1e2c76049,0xd65b0173e89c24a,0x86da02e9b1534c7,0xa5d80321b6e94c7,0x7aed42c586901b3,0xa7ed63c914250b8,0xe87b36c9d54120a,0xb5da4e8793021c6,0x69c8ade510327b4,
      0xa6c95de824103b7,0xd4ecb637a019285,0xa6e8db3124590c7,0x5c9dae821374b60,0xa5e8c9d742013b6,0xb87d9ec2365410a,0xa6e8cd9123405b7,0xe75bda9c4301628,0x95b7cde842031a6,0xabde548207196c3,
      0x96eda03b75142c8,0x8aed6397c4152b0,0x86edb153c9042a7,0x95eb67d83c102a4,0xa6ec83d954021b7,0xa9cd6e1582743b0,0xa4ed8c7502931b6,0x6ed9bc834052a71,0x95cb7ed802431a6,0xb89cde47536012a,
      0xa7edc92435016b8,0xd85ecb417a63029,0x95bec732d8401a6,0xe84cab6d5173209,0x95cde7b821034a6,0x97dcbe2483156a0,0x94cdbe6872031a5,0x86bceda71204395,0x85abdce72134096,0xdae2386705b419c,
      0x8c712a03ed946b5,0x7cb2951408ed3a6,0x7c8231409deb5a6,0xd7b3905214e8c6a,0xc5910d6a23e7b48,0xc6a41230e9d8b57,0xc79120634deab58,0xa6813204bcde957,0xd5e17ab4c069238,0xe6c983ad107425b,
      0xd9c73ae0168425b,0x8ea96d723c501b4,0x6e98ad5c34720b1,0x8c49dbe761253a0,0xd59eb8206a31c47,0xc7e95b61d82430a,0xe4cd38b27a16905,0xd5e6c8ba3149027,0xb6d89ce4312750a,0x9c58de6b27304a1,
      0x6d89ceb432175a0,0xe8b7a5c30d21469,0xd5b38061e9c4a27,0xb7c8e9615d3402a,0xd8c3e596b01472a,0x9e6da4c502783b1,0xe4adbc371892605,0xd4c5e8b6920173a,0x9e6c8d547b312a0,0x8e9c7b6d51032a4,
      0x8e7c6d5b3a40192,0xe6d5c4b3a291807,0xd7a5e8bc0143629,0xd8e9bc13507642a,0x8d9eb631c7420a5,0xb8d4ea56c107239,0xe7a8db2c4136509,0x7e8bc4d6a501293,0xc6b5eda87403129,0x8d7ceb5a6412390,
      0xd7c69eab0152438,0xd9bc8260e14375a,0xc69a2140d7eb538,0xe38dca9265b7014,0xe8bc563d07a4219,0xa5e98db142c6037,0x5eda4cb93860271,0xc8ed64a7b352019,0xc5eda48b3196027,0x8ec75da61b34092,
      0xa6ec8b47d302159,0x5de8c62b93740a1,0x6ed4cb29a185073,0x9cb6d8e714302a5,0x7eb9cd8236041a5,0xd7ce5ab69401238,0xe6cd5b93a428017,0x7ca8bde13624590,0xb9dce602714538a,0x6bcea571d823094,
      0x7edac369b012485,0x6adeb428c931075,0x8bea6dc43205791,0x8ced75b6a302491,0xc8eda5b70214639,0xd6e9a4c732b5108,0x7dae8c6b4205193,0xd6e8c5a2b491307,0xb5a8dce94360217,0x7ed95cb64a30281,
      0xa8bedc103542679,0xe7abcd245960138,0xe7dac946b105238,0xb6eda925c841037,0xe7c9ba3d6504128,0x7e9ca6d3b154280,0x8eabcd543760192,0xb6d8ec94a102537,0xd6ae8c9b2413057,0xcd842a37096e51b,
      0xbc65012ade78439,0x869204de1abc375,0xab124605edc3897,0xdb31927054ec86a,0xc5410d68a2e79b3,0x7952014dea8cb36,0xca5172430edb689,0x7b41320a9dce865,0xbd095482613ce7a,0xa9501234de7bc68,
      0xc86021543ead9b7,0xa8304521bc9de67,0xba13086752ced49,0xb6130c9582de7a4,0xb6832104d7eca95,0xb81360542dce9a7,0xa7104253edbc896,0xda47315b6802ec9,0xc94510da7632eb8,0xb630c918d742ea5,
      0xb704c815d926ea3,0xb71593026dc8ea4,0xb71360c94e82da5,0xa50b61c72d83e94,0xb8051423ec96da7,0xc908261573eadb4,0xb7012d8364e9ca5,0xb60524c819e7da3,0xb7213450d8eac96,0xb75834012ecad96,
      0xa62014d73bc8e95,0xa7124503cbd9e86,0xca324608715edb9,0xb74210d9538cea6,0xb8451302ea6dc97,0xa601c724d83be95,0xb82405361e9dca7,0xa60123d74c8be95,0xa7021453ce8bd96,0xa80416c235bde97,
      0xa7042b8163cde95,0xa72130c846bed95,0x96210ac743bed85,0xa7120345c9ebd86,0xa83156024bcde97,0x960312b74acde85,0x97304251dbace86,0xeba768d294153c0,0x9b41ce78230ad56,0xc9248eb63107da5,
      0x9624dec7013ab85,0xcd582ae3641709b,0xb865ed920341ca7,0xeb6975cd834201a,0xb738dea64210c95,0xda6be89023147c5,0xb96ed8410253ca7,0xde649b8c102537a,0x974eadb61023c85,0xe67cdb9015348a2,
      0xa83edb704612c95,0xa76ecd941305b82,0xa74ecd961302b85,0xb8519ea7cd34206,0xb8e67a3d5490c21,0x7bda6e839520c41,0xdb79e8c4130652a,0x5ecab4d73809621,0x6e9dca72530b841,0x9bde6a371584c02,
      0xea58db627c34019,0xc98bd2e674531a0,0xe67bac83d201594,0xdc4eb8936a10257,0xb78adec53260194,0xc7de52b31a90486,0xd85b1063e9ac247,0x9d4b01627ae8c35,0x9c570231ade8b46,0xcd5e781b923640a,
      0xce7d86b4032915a,0xc7b95ed826143a0,0xe6abc8d31027495,0xea6b8c2d3570419,0xe7cdba613408295,0xce7d5ba96013248,0xea6d915b23c8407,0x7dc3e6ba1945802,0x9cea4d657082b31,0xe9bd8c4265317a0,
      0x9ce7b35d6804a21,0xec7bd69a4521038,0xb5cd9ae37821064,0x7dec834ab610952,0xd5c9e6a80b31274,0xde5987b2ac04136,0x7ed9c5ab6134820,0x7bdcea924053861,0xbca586d7320e194,0xba901372ecd5468,
      0xc9b123067ead458,0xa9830261cedb547,0xda91324580ebc67,0xa6710bd823ce945,0xc7801253dbea946,0xc95630271deba84,0xb8624031cde9a75,0xdb527a41089ec63,0xc9604312da7eb85,0xc97421305ebda86,
      0xb8516203ecad974,0xca83605214deb97,0xa8501db623ec974,0xa8520613cbed974,0xb97154302cdea86,0xa8604123decb975,0xd3c9bea16784502,0xc9614eb8503da72,0xcde8769b314025a,0xc961eb85240da73,
      0x8b5dec7634a9102,0xb852dea7410c963,0xec95d6b42380a17,0xa4ce937d815b602,0xdbe467a8c250319,0xdc83eb964012a75,0xde658cab2413790,0xedc93b54270681a,0xaed68b47c213059,0xce87d63b52a4091,
      0xeba37c5d0816249,0xe69c7bd25843a10,0xec87ad51b064392,0xec68db472a35190,0xde68ab4c5712093,0xdca65e9b1732048,0x98dbec64712a503,0xdcae916035472b8,0xad783501ce9b462,0xe5ba9d2864c1703,
      0xace7b538d461209,0xc68e9db413a0752,0x9c7ed3b5a610284,0xd9e78bc45136a20,0xb6c8ad4e3572901,0xe7b4d693c581a02,0xae9c57d6820b431,0xdbc5e479a182036,0xe9d5b7c482a3016,0x8e7d6c4b3a29150,
      0xbe6da8c12539470,0xdbe694ac1825307,0xdeb5869ca204317,0xdea59b4280c6317,0xc9ed678b5230a41,0xbe7cd83a5046192,0x9de86c75b43a201,0xda5c8eb27193460,0xd6ceab384951720,0xd8ea7bc62350941,
      0x8de7ac65b349120,0xb79adec40513826,0xcbe49ad25780136,0xeda6cb835901247,0xea6dc952b841073,0xbe7dca495613082,0xec6adb593841270,0xba7ed9c52614083,0xdeb5c89a2743016,0xcd6a8e9b5012473,
      0xdcea706125934b8,0xda791230eb8c546,0xd9b614730eac825,0xab762041ced8935,0xdb7512a408ec963,0xc9630da741eb852,0xc9752013daeb864,0xca8621053deb974,0xb9750312ecda864,0xebda4862c537109,
      0xcbe976d230854a1,0xeb974cd68120a35,0xdca5be413872690,0xaec74d831b62095,0xace65d7b8132490,0x8aed4b9570c2361,0xa9de87c365b0241,0xecd638a9b520174,0xedac93056247b81,0xadc7e48b5203691,
      0xb7e96d85c41a302,0xcda8e6b50732491,0xebc5a9d73428061,0x9de6b4a758c2103,0xace956d834b7201,0xd9ca6eb48013527,0x9ec6db4a5381270,0xaedc986723b5041,0xdce6ab942850173,0xbd7e9ca65320814,
      0xedba9876421c035,0xc9a57102edb6834,0xdb9642071eca853,0xca864021deb9753,0x6aecd498b713250,0xced862b97341a50,0x79deb468ca12503,0xab8ed1c72359064,0xaec8d3596b24107,0xdae75cb86340912,
      0xceda845b9703216,0xcbd9e5830261a47,0xdce4b863a752901,0xdc6ae5b39708241,0xed9ba5c47213806,0xeac7d5b39480126,0xe8d7c6b5a491302,0xbde697ac4305812,0xedb859a6c410273,0xc8eb67d953a2401,
      0xace8d9574b20613,0xeca895db7204316,0xe8dab4c67192305,0xdbec749a8613205,0xeadbc7093612584,0xdb975301eca8642,0x8bce964ad352701,0xc98e7da35b20614,0x9ed7cb63a428105,0xd9aec7684b50213,
      0xcabd8e751602934,0xae9d86c5b231470,0xdc69eba75380124,0x9ec8db47a236015,0xbedca5987234160,0xde87b9a0c324615,0xdae8b7c45293106,0xa9edb47c2836501,0xec98db476a30152,0xbc97eda38516204,
      0xaeb8d73c6295041,0xadec897b5362014,0xcebd6a594827130,0xcedba6984352701,0xebcd7a839615204,0xedb79ca54682310,0xda89eb4c1760532,0xdeb9ca548620731,0xdbea978c2563401,0xdeba9c837641250,
      0xdecb8a764903152,0xceb8da679352140,0xaedb9c864275013,0xead8c6b59472301,0xed9bc87a5631420,0xdcea768b9410253,0xecadb9687425103,0xecbda7589631240,0xedcba9857362410,0xcedba8697345012,
      0xdecab8967453120,0xedcba9876543210]

def witnesses : ℕ → List ℕ
  | 0 => words0
  | 1 => words1
  | 2 => words2
  | 3 => words3
  | 4 => words4
  | 5 => words5
  | 6 => words6
  | 7 => words7
  | 8 => words8
  | 9 => words9
  | 10 => words10
  | 11 => words11
  | 12 => words12
  | 13 => words13
  | 14 => words14
  | 15 => words15
  | _ => []

end DifferencePatterns

namespace DifferencePatterns
open OMA.S_oeis_a343419

private def masks0 : List ℕ := [0]
private def a0g0 : List ℕ := [0]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound0c0 : {v : ℕ // counts 0 masks0 a0g0 = v} :=
  ⟨1, by decide +kernel⟩
private def groups0 : List (List ℕ) := [a0g0]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact0 : a343419 0 = table 0 := by
  have hm : masks 0 = masks0 := by decide +kernel
  have hg : groups0.flatten = masks0 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 0 masks0 groups0 hm hg).trans_eq
    have h0 : counts 0 masks0 a0g0 = 1 := bound0c0.property
    simp only [groups0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
    rfl
  · have hw : witnessCheck 0 (witnesses 0) = true := by decide +kernel
    have hl : (witnesses 0).length = table 0 := by decide +kernel
    exact hl ▸ lower_bound 0 (witnesses 0) hw

private def masks1 : List ℕ := [0]
private def a1g0 : List ℕ := [0]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound1c0 : {v : ℕ // counts 1 masks1 a1g0 = v} :=
  ⟨1, by decide +kernel⟩
private def groups1 : List (List ℕ) := [a1g0]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact1 : a343419 1 = table 1 := by
  have hm : masks 1 = masks1 := by decide +kernel
  have hg : groups1.flatten = masks1 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 1 masks1 groups1 hm hg).trans_eq
    have h0 : counts 1 masks1 a1g0 = 1 := bound1c0.property
    simp only [groups1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
    rfl
  · have hw : witnessCheck 1 (witnesses 1) = true := by decide +kernel
    have hl : (witnesses 1).length = table 1 := by decide +kernel
    exact hl ▸ lower_bound 1 (witnesses 1) hw

private def masks2 : List ℕ := [0,1]
private def a2g0 : List ℕ := [0,1]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound2c0 : {v : ℕ // counts 2 masks2 a2g0 = v} :=
  ⟨2, by decide +kernel⟩
private def groups2 : List (List ℕ) := [a2g0]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact2 : a343419 2 = table 2 := by
  have hm : masks 2 = masks2 := by decide +kernel
  have hg : groups2.flatten = masks2 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 2 masks2 groups2 hm hg).trans_eq
    have h0 : counts 2 masks2 a2g0 = 2 := bound2c0.property
    simp only [groups2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
    rfl
  · have hw : witnessCheck 2 (witnesses 2) = true := by decide +kernel
    have hl : (witnesses 2).length = table 2 := by decide +kernel
    exact hl ▸ lower_bound 2 (witnesses 2) hw

private def masks3 : List ℕ := [0,2,3]
private def a3g0 : List ℕ := [0,2,3]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound3c0 : {v : ℕ // counts 3 masks3 a3g0 = v} :=
  ⟨4, by decide +kernel⟩
private def groups3 : List (List ℕ) := [a3g0]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact3 : a343419 3 = table 3 := by
  have hm : masks 3 = masks3 := by decide +kernel
  have hg : groups3.flatten = masks3 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 3 masks3 groups3 hm hg).trans_eq
    have h0 : counts 3 masks3 a3g0 = 4 := bound3c0.property
    simp only [groups3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
    rfl
  · have hw : witnessCheck 3 (witnesses 3) = true := by decide +kernel
    have hl : (witnesses 3).length = table 3 := by decide +kernel
    exact hl ▸ lower_bound 3 (witnesses 3) hw

private def masks4 : List ℕ := [0,2,4,6,7]
private def a4g0 : List ℕ := [0,2,4,6,7]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound4c0 : {v : ℕ // counts 4 masks4 a4g0 = v} :=
  ⟨8, by decide +kernel⟩
private def groups4 : List (List ℕ) := [a4g0]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact4 : a343419 4 = table 4 := by
  have hm : masks 4 = masks4 := by decide +kernel
  have hg : groups4.flatten = masks4 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 4 masks4 groups4 hm hg).trans_eq
    have h0 : counts 4 masks4 a4g0 = 8 := bound4c0.property
    simp only [groups4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
    rfl
  · have hw : witnessCheck 4 (witnesses 4) = true := by decide +kernel
    have hl : (witnesses 4).length = table 4 := by decide +kernel
    exact hl ▸ lower_bound 4 (witnesses 4) hw

private def masks5 : List ℕ := [0,4,8,10,12,14,15]
private def a5g0 : List ℕ := [0,4,8,10,12,14,15]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound5c0 : {v : ℕ // counts 5 masks5 a5g0 = v} :=
  ⟨12, by decide +kernel⟩
private def groups5 : List (List ℕ) := [a5g0]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact5 : a343419 5 = table 5 := by
  have hm : masks 5 = masks5 := by decide +kernel
  have hg : groups5.flatten = masks5 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 5 masks5 groups5 hm hg).trans_eq
    have h0 : counts 5 masks5 a5g0 = 12 := bound5c0.property
    simp only [groups5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
    rfl
  · have hw : witnessCheck 5 (witnesses 5) = true := by decide +kernel
    have hl : (witnesses 5).length = table 5 := by decide +kernel
    exact hl ▸ lower_bound 5 (witnesses 5) hw

private def masks6 : List ℕ := [0,4,8,10,12,16,20,24,26,28,30,31]
private def a6g0 : List ℕ := [0,4,8,10,12,16,20,24,26,28,30,31]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound6c0 : {v : ℕ // counts 6 masks6 a6g0 = v} :=
  ⟨24, by decide +kernel⟩
private def groups6 : List (List ℕ) := [a6g0]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact6 : a343419 6 = table 6 := by
  have hm : masks 6 = masks6 := by decide +kernel
  have hg : groups6.flatten = masks6 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 6 masks6 groups6 hm hg).trans_eq
    have h0 : counts 6 masks6 a6g0 = 24 := bound6c0.property
    simp only [groups6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
    rfl
  · have hw : witnessCheck 6 (witnesses 6) = true := by decide +kernel
    have hl : (witnesses 6).length = table 6 := by decide +kernel
    exact hl ▸ lower_bound 6 (witnesses 6) hw

private def masks7 : List ℕ := [0,8,16,24,32,36,40,42,44,48,52,56,58,60,62,63]
private def a7g0 : List ℕ := [0,8,16,24,32,36,40,42,44,48,52,56]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound7c0 : {v : ℕ // counts 7 masks7 a7g0 = v} :=
  ⟨30, by decide +kernel⟩
private def a7g1 : List ℕ := [58,60,62,63]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound7c1 : {v : ℕ // counts 7 masks7 a7g1 = v} :=
  ⟨4, by decide +kernel⟩
private def groups7 : List (List ℕ) := [a7g0,a7g1]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact7 : a343419 7 = table 7 := by
  have hm : masks 7 = masks7 := by decide +kernel
  have hg : groups7.flatten = masks7 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 7 masks7 groups7 hm hg).trans_eq
    have h0 : counts 7 masks7 a7g0 = 30 := bound7c0.property
    have h1 : counts 7 masks7 a7g1 = 4 := bound7c1.property
    simp only [groups7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1]
    rfl
  · have hw : witnessCheck 7 (witnesses 7) = true := by decide +kernel
    have hl : (witnesses 7).length = table 7 := by decide +kernel
    exact hl ▸ lower_bound 7 (witnesses 7) hw

private def masks8 : List ℕ := [0,8,16,24,32,36,40,42,48,52,56,64,72,80,88,96,100,104,106,108,112,116,120,122,124,126,127]
private def a8g0 : List ℕ := [0,8,16,24,32,36,40,42,48,52,56,64]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound8c0 : {v : ℕ // counts 8 masks8 a8g0 = v} :=
  ⟨42, by decide +kernel⟩
private def a8g1 : List ℕ := [72,80,88,96,100,104,106,108,112,116,120,122]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound8c1 : {v : ℕ // counts 8 masks8 a8g1 = v} :=
  ⟨17, by decide +kernel⟩
private def a8g2 : List ℕ := [124,126,127]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound8c2 : {v : ℕ // counts 8 masks8 a8g2 = v} :=
  ⟨3, by decide +kernel⟩
private def groups8 : List (List ℕ) := [a8g0,a8g1,a8g2]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact8 : a343419 8 = table 8 := by
  have hm : masks 8 = masks8 := by decide +kernel
  have hg : groups8.flatten = masks8 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 8 masks8 groups8 hm hg).trans_eq
    have h0 : counts 8 masks8 a8g0 = 42 := bound8c0.property
    have h1 : counts 8 masks8 a8g1 = 17 := bound8c1.property
    have h2 : counts 8 masks8 a8g2 = 3 := bound8c2.property
    simp only [groups8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2]
    rfl
  · have hw : witnessCheck 8 (witnesses 8) = true := by decide +kernel
    have hl : (witnesses 8).length = table 8 := by decide +kernel
    exact hl ▸ lower_bound 8 (witnesses 8) hw

private def masks9 : List ℕ := [0,16,32,36,48,64,80,96,100,112,128,136,144,152,160,164,168,170,176,180,184,192,200,208,216,224,228,232,234,236,240,244,248,250,252,254,255]
private def a9g0 : List ℕ := [0,16,32,36,48,64,80,96,100,112,128,136]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound9c0 : {v : ℕ // counts 9 masks9 a9g0 = v} :=
  ⟨56, by decide +kernel⟩
private def a9g1 : List ℕ := [144,152,160,164,168,170,176,180,184,192,200,208]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound9c1 : {v : ℕ // counts 9 masks9 a9g1 = v} :=
  ⟨18, by decide +kernel⟩
private def a9g2 : List ℕ := [216,224,228,232,234,236,240,244,248,250,252,254]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound9c2 : {v : ℕ // counts 9 masks9 a9g2 = v} :=
  ⟨13, by decide +kernel⟩
private def a9g3 : List ℕ := [255]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound9c3 : {v : ℕ // counts 9 masks9 a9g3 = v} :=
  ⟨1, by decide +kernel⟩
private def groups9 : List (List ℕ) := [a9g0,a9g1,a9g2,a9g3]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact9 : a343419 9 = table 9 := by
  have hm : masks 9 = masks9 := by decide +kernel
  have hg : groups9.flatten = masks9 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 9 masks9 groups9 hm hg).trans_eq
    have h0 : counts 9 masks9 a9g0 = 56 := bound9c0.property
    have h1 : counts 9 masks9 a9g1 = 18 := bound9c1.property
    have h2 : counts 9 masks9 a9g2 = 13 := bound9c2.property
    have h3 : counts 9 masks9 a9g3 = 1 := bound9c3.property
    simp only [groups9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3]
    rfl
  · have hw : witnessCheck 9 (witnesses 9) = true := by decide +kernel
    have hl : (witnesses 9).length = table 9 := by decide +kernel
    exact hl ▸ lower_bound 9 (witnesses 9) hw

private def masks10 : List ℕ := [0,16,32,48,64,80,96,112,128,136,144,160,168,170,176,192,200,208,224,232,240,256,272,288,292,304,320,336,352,356,368,384,392,400,408,416,420,424,426,432,436,440,448,456,464,472,480,484,488,490,492,496,500,504,506,508,510,511]
private def a10g0 : List ℕ := [0,16,32,48,64,80,96,112,128,136,144,160]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound10c0 : {v : ℕ // counts 10 masks10 a10g0 = v} :=
  ⟨65, by decide +kernel⟩
private def a10g1 : List ℕ := [168,170,176,192,200,208,224,232,240,256,272,288]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound10c1 : {v : ℕ // counts 10 masks10 a10g1 = v} :=
  ⟨34, by decide +kernel⟩
private def a10g2 : List ℕ := [292,304,320,336,352,356,368,384,392,400,408,416]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound10c2 : {v : ℕ // counts 10 masks10 a10g2 = v} :=
  ⟨23, by decide +kernel⟩
private def a10g3 : List ℕ := [420,424,426,432,436,440,448,456,464,472,480,484]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound10c3 : {v : ℕ // counts 10 masks10 a10g3 = v} :=
  ⟨16, by decide +kernel⟩
private def a10g4 : List ℕ := [488,490,492,496,500,504,506,508,510,511]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound10c4 : {v : ℕ // counts 10 masks10 a10g4 = v} :=
  ⟨10, by decide +kernel⟩
private def groups10 : List (List ℕ) := [a10g0,a10g1,a10g2,a10g3,a10g4]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact10 : a343419 10 = table 10 := by
  have hm : masks 10 = masks10 := by decide +kernel
  have hg : groups10.flatten = masks10 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 10 masks10 groups10 hm hg).trans_eq
    have h0 : counts 10 masks10 a10g0 = 65 := bound10c0.property
    have h1 : counts 10 masks10 a10g1 = 34 := bound10c1.property
    have h2 : counts 10 masks10 a10g2 = 23 := bound10c2.property
    have h3 : counts 10 masks10 a10g3 = 16 := bound10c3.property
    have h4 : counts 10 masks10 a10g4 = 10 := bound10c4.property
    simp only [groups10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4]
    rfl
  · have hw : witnessCheck 10 (witnesses 10) = true := by decide +kernel
    have hl : (witnesses 10).length = table 10 := by decide +kernel
    exact hl ▸ lower_bound 10 (witnesses 10) hw

private def masks11 : List ℕ := [0,32,64,96,128,136,160,192,200,224,256,288,292,320,352,384,392,416,420,448,456,480,512,528,544,560,576,592,608,624,640,648,656,672,680,682,688,704,712,720,736,744,752,768,784,800,804,816,832,848,864,868,880,896,904,912,920,928,932,936,938,944,948,952,960,968,976,984,992,996,1000,1002,1004,1008,1012,1016,1018,1020,1022,1023]
private def a11g0 : List ℕ := [0,32,64,96,128,136,160,192,200,224,256,288]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound11c0 : {v : ℕ // counts 11 masks11 a11g0 = v} :=
  ⟨92, by decide +kernel⟩
private def a11g1 : List ℕ := [292,320,352,384,392,416,420,448,456,480,512,528]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound11c1 : {v : ℕ // counts 11 masks11 a11g1 = v} :=
  ⟨39, by decide +kernel⟩
private def a11g2 : List ℕ := [544,560,576,592,608,624,640,648,656,672,680,682]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound11c2 : {v : ℕ // counts 11 masks11 a11g2 = v} :=
  ⟨19, by decide +kernel⟩
private def a11g3 : List ℕ := [688,704,712,720,736,744,752,768,784,800,804,816]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound11c3 : {v : ℕ // counts 11 masks11 a11g3 = v} :=
  ⟨22, by decide +kernel⟩
private def a11g4 : List ℕ := [832,848,864,868,880,896,904,912,920,928,932,936]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound11c4 : {v : ℕ // counts 11 masks11 a11g4 = v} :=
  ⟨15, by decide +kernel⟩
private def a11g5 : List ℕ := [938,944,948,952,960,968,976,984,992,996,1000,1002]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound11c5 : {v : ℕ // counts 11 masks11 a11g5 = v} :=
  ⟨13, by decide +kernel⟩
private def a11g6 : List ℕ := [1004,1008,1012,1016,1018,1020,1022,1023]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound11c6 : {v : ℕ // counts 11 masks11 a11g6 = v} :=
  ⟨8, by decide +kernel⟩
private def groups11 : List (List ℕ) := [a11g0,a11g1,a11g2,a11g3,a11g4,a11g5,a11g6]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact11 : a343419 11 = table 11 := by
  have hm : masks 11 = masks11 := by decide +kernel
  have hg : groups11.flatten = masks11 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 11 masks11 groups11 hm hg).trans_eq
    have h0 : counts 11 masks11 a11g0 = 92 := bound11c0.property
    have h1 : counts 11 masks11 a11g1 = 39 := bound11c1.property
    have h2 : counts 11 masks11 a11g2 = 19 := bound11c2.property
    have h3 : counts 11 masks11 a11g3 = 22 := bound11c3.property
    have h4 : counts 11 masks11 a11g4 = 15 := bound11c4.property
    have h5 : counts 11 masks11 a11g5 = 13 := bound11c5.property
    have h6 : counts 11 masks11 a11g6 = 8 := bound11c6.property
    simp only [groups11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6]
    rfl
  · have hw : witnessCheck 11 (witnesses 11) = true := by decide +kernel
    have hl : (witnesses 11).length = table 11 := by decide +kernel
    exact hl ▸ lower_bound 11 (witnesses 11) hw

private def masks12 : List ℕ := [0,32,64,96,128,136,160,192,224,256,288,292,320,352,384,392,416,448,480,512,528,544,576,592,608,640,648,656,672,680,682,704,720,736,768,784,800,804,832,848,864,868,896,904,912,920,928,936,960,976,992,1024,1056,1088,1120,1152,1160,1184,1216,1224,1248,1280,1312,1316,1344,1376,1408,1416,1440,1444,1472,1480,1504,1536,1552,1568,1584,1600,1616,1632,1648,1664,1672,1680,1696,1704,1706,1712,1728,1736,1744,1760,1768,1776,1792,1808,1824,1828,1840,1856,1872,1888,1892,1904,1920,1928,1936,1944,1952,1956,1960,1962,1968,1972,1976,1984,1992,2000,2008,2016,2020,2024,2026,2028,2032,2036,2040,2042,2044,2046,2047]
private def a12g0 : List ℕ := [0,32,64,96,128,136,160,192,224,256,288,292]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c0 : {v : ℕ // counts 12 masks12 a12g0 = v} :=
  ⟨122, by decide +kernel⟩
private def a12g1 : List ℕ := [320,352,384,392,416,448,480,512,528,544,576,592]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c1 : {v : ℕ // counts 12 masks12 a12g1 = v} :=
  ⟨29, by decide +kernel⟩
private def a12g2 : List ℕ := [608,640,648,656,672,680,682,704,720,736,768,784]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c2 : {v : ℕ // counts 12 masks12 a12g2 = v} :=
  ⟨14, by decide +kernel⟩
private def a12g3 : List ℕ := [800,804,832,848,864,868,896,904,912,920,928,936]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c3 : {v : ℕ // counts 12 masks12 a12g3 = v} :=
  ⟨12, by decide +kernel⟩
private def a12g4 : List ℕ := [960,976,992,1024,1056,1088,1120,1152,1160,1184,1216,1224]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c4 : {v : ℕ // counts 12 masks12 a12g4 = v} :=
  ⟨74, by decide +kernel⟩
private def a12g5 : List ℕ := [1248,1280,1312,1316,1344,1376,1408,1416,1440,1444,1472,1480]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c5 : {v : ℕ // counts 12 masks12 a12g5 = v} :=
  ⟨16, by decide +kernel⟩
private def a12g6 : List ℕ := [1504,1536,1552,1568,1584,1600,1616,1632,1648,1664,1672,1680]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c6 : {v : ℕ // counts 12 masks12 a12g6 = v} :=
  ⟨34, by decide +kernel⟩
private def a12g7 : List ℕ := [1696,1704,1706,1712,1728,1736,1744,1760,1768,1776,1792,1808]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c7 : {v : ℕ // counts 12 masks12 a12g7 = v} :=
  ⟨20, by decide +kernel⟩
private def a12g8 : List ℕ := [1824,1828,1840,1856,1872,1888,1892,1904,1920,1928,1936,1944]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c8 : {v : ℕ // counts 12 masks12 a12g8 = v} :=
  ⟨15, by decide +kernel⟩
private def a12g9 : List ℕ := [1952,1956,1960,1962,1968,1972,1976,1984,1992,2000,2008,2016]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c9 : {v : ℕ // counts 12 masks12 a12g9 = v} :=
  ⟨13, by decide +kernel⟩
private def a12g10 : List ℕ := [2020,2024,2026,2028,2032,2036,2040,2042,2044,2046,2047]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound12c10 : {v : ℕ // counts 12 masks12 a12g10 = v} :=
  ⟨11, by decide +kernel⟩
private def groups12 : List (List ℕ) := [a12g0,a12g1,a12g2,a12g3,a12g4,a12g5,a12g6,a12g7,a12g8,a12g9,a12g10]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact12 : a343419 12 = table 12 := by
  have hm : masks 12 = masks12 := by decide +kernel
  have hg : groups12.flatten = masks12 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 12 masks12 groups12 hm hg).trans_eq
    have h0 : counts 12 masks12 a12g0 = 122 := bound12c0.property
    have h1 : counts 12 masks12 a12g1 = 29 := bound12c1.property
    have h2 : counts 12 masks12 a12g2 = 14 := bound12c2.property
    have h3 : counts 12 masks12 a12g3 = 12 := bound12c3.property
    have h4 : counts 12 masks12 a12g4 = 74 := bound12c4.property
    have h5 : counts 12 masks12 a12g5 = 16 := bound12c5.property
    have h6 : counts 12 masks12 a12g6 = 34 := bound12c6.property
    have h7 : counts 12 masks12 a12g7 = 20 := bound12c7.property
    have h8 : counts 12 masks12 a12g8 = 15 := bound12c8.property
    have h9 : counts 12 masks12 a12g9 = 13 := bound12c9.property
    have h10 : counts 12 masks12 a12g10 = 11 := bound12c10.property
    simp only [groups12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rfl
  · have hw : witnessCheck 12 (witnesses 12) = true := by decide +kernel
    have hl : (witnesses 12).length = table 12 := by decide +kernel
    exact hl ▸ lower_bound 12 (witnesses 12) hw

private def masks13 : List ℕ := [0,64,128,192,256,320,384,448,512,528,576,640,656,704,768,784,832,896,912,960,1024,1088,1152,1216,1280,1344,1408,1472,1536,1552,1600,1664,1680,1728,1792,1808,1856,1920,1936,1984,2048,2080,2112,2144,2176,2184,2208,2240,2272,2304,2336,2340,2368,2400,2432,2440,2464,2496,2528,2560,2576,2592,2624,2640,2656,2688,2696,2704,2720,2728,2730,2752,2768,2784,2816,2832,2848,2852,2880,2896,2912,2916,2944,2952,2960,2968,2976,2984,3008,3024,3040,3072,3104,3136,3168,3200,3208,3232,3264,3272,3296,3328,3360,3364,3392,3424,3456,3464,3488,3492,3520,3528,3552,3584,3600,3616,3632,3648,3664,3680,3696,3712,3720,3728,3744,3752,3754,3760,3776,3784,3792,3808,3816,3824,3840,3856,3872,3876,3888,3904,3920,3936,3940,3952,3968,3976,3984,3992,4000,4004,4008,4010,4016,4020,4024,4032,4040,4048,4056,4064,4068,4072,4074,4076,4080,4084,4088,4090,4092,4094,4095]
private def a13g0 : List ℕ := [0,64,128,192,256,320,384,448,512,528,576,640]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c0 : {v : ℕ // counts 13 masks13 a13g0 = v} :=
  ⟨175, by decide +kernel⟩
private def a13g1 : List ℕ := [656,704,768,784,832,896,912,960,1024,1088,1152,1216]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c1 : {v : ℕ // counts 13 masks13 a13g1 = v} :=
  ⟨38, by decide +kernel⟩
private def a13g2 : List ℕ := [1280,1344,1408,1472,1536,1552,1600,1664,1680,1728,1792,1808]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c2 : {v : ℕ // counts 13 masks13 a13g2 = v} :=
  ⟨16, by decide +kernel⟩
private def a13g3 : List ℕ := [1856,1920,1936,1984,2048,2080,2112,2144,2176,2184,2208,2240]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c3 : {v : ℕ // counts 13 masks13 a13g3 = v} :=
  ⟨65, by decide +kernel⟩
private def a13g4 : List ℕ := [2272,2304,2336,2340,2368,2400,2432,2440,2464,2496,2528,2560]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c4 : {v : ℕ // counts 13 masks13 a13g4 = v} :=
  ⟨26, by decide +kernel⟩
private def a13g5 : List ℕ := [2576,2592,2624,2640,2656,2688,2696,2704,2720,2728,2730,2752]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c5 : {v : ℕ // counts 13 masks13 a13g5 = v} :=
  ⟨12, by decide +kernel⟩
private def a13g6 : List ℕ := [2768,2784,2816,2832,2848,2852,2880,2896,2912,2916,2944,2952]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c6 : {v : ℕ // counts 13 masks13 a13g6 = v} :=
  ⟨12, by decide +kernel⟩
private def a13g7 : List ℕ := [2960,2968,2976,2984,3008,3024,3040,3072,3104,3136,3168,3200]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c7 : {v : ℕ // counts 13 masks13 a13g7 = v} :=
  ⟨34, by decide +kernel⟩
private def a13g8 : List ℕ := [3208,3232,3264,3272,3296,3328,3360,3364,3392,3424,3456,3464]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c8 : {v : ℕ // counts 13 masks13 a13g8 = v} :=
  ⟨13, by decide +kernel⟩
private def a13g9 : List ℕ := [3488,3492,3520,3528,3552,3584,3600,3616,3632,3648,3664,3680]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c9 : {v : ℕ // counts 13 masks13 a13g9 = v} :=
  ⟨20, by decide +kernel⟩
private def a13g10 : List ℕ := [3696,3712,3720,3728,3744,3752,3754,3760,3776,3784,3792,3808]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c10 : {v : ℕ // counts 13 masks13 a13g10 = v} :=
  ⟨12, by decide +kernel⟩
private def a13g11 : List ℕ := [3816,3824,3840,3856,3872,3876,3888,3904,3920,3936,3940,3952]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c11 : {v : ℕ // counts 13 masks13 a13g11 = v} :=
  ⟨15, by decide +kernel⟩
private def a13g12 : List ℕ := [3968,3976,3984,3992,4000,4004,4008,4010,4016,4020,4024,4032]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c12 : {v : ℕ // counts 13 masks13 a13g12 = v} :=
  ⟨13, by decide +kernel⟩
private def a13g13 : List ℕ := [4040,4048,4056,4064,4068,4072,4074,4076,4080,4084,4088,4090]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c13 : {v : ℕ // counts 13 masks13 a13g13 = v} :=
  ⟨12, by decide +kernel⟩
private def a13g14 : List ℕ := [4092,4094,4095]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound13c14 : {v : ℕ // counts 13 masks13 a13g14 = v} :=
  ⟨3, by decide +kernel⟩
private def groups13 : List (List ℕ) := [a13g0,a13g1,a13g2,a13g3,a13g4,a13g5,a13g6,a13g7,a13g8,a13g9,a13g10,a13g11,a13g12,a13g13,a13g14]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact13 : a343419 13 = table 13 := by
  have hm : masks 13 = masks13 := by decide +kernel
  have hg : groups13.flatten = masks13 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 13 masks13 groups13 hm hg).trans_eq
    have h0 : counts 13 masks13 a13g0 = 175 := bound13c0.property
    have h1 : counts 13 masks13 a13g1 = 38 := bound13c1.property
    have h2 : counts 13 masks13 a13g2 = 16 := bound13c2.property
    have h3 : counts 13 masks13 a13g3 = 65 := bound13c3.property
    have h4 : counts 13 masks13 a13g4 = 26 := bound13c4.property
    have h5 : counts 13 masks13 a13g5 = 12 := bound13c5.property
    have h6 : counts 13 masks13 a13g6 = 12 := bound13c6.property
    have h7 : counts 13 masks13 a13g7 = 34 := bound13c7.property
    have h8 : counts 13 masks13 a13g8 = 13 := bound13c8.property
    have h9 : counts 13 masks13 a13g9 = 20 := bound13c9.property
    have h10 : counts 13 masks13 a13g10 = 12 := bound13c10.property
    have h11 : counts 13 masks13 a13g11 = 15 := bound13c11.property
    have h12 : counts 13 masks13 a13g12 = 13 := bound13c12.property
    have h13 : counts 13 masks13 a13g13 = 12 := bound13c13.property
    have h14 : counts 13 masks13 a13g14 = 3 := bound13c14.property
    simp only [groups13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
    rfl
  · have hw : witnessCheck 13 (witnesses 13) = true := by decide +kernel
    have hl : (witnesses 13).length = table 13 := by decide +kernel
    exact hl ▸ lower_bound 13 (witnesses 13) hw

private def masks14 : List ℕ := [0,64,128,192,256,320,384,448,512,528,576,640,704,768,784,832,896,960,1024,1088,1152,1216,1280,1344,1408,1472,1536,1552,1600,1664,1728,1792,1808,1856,1920,1984,2048,2080,2112,2176,2184,2208,2240,2304,2336,2340,2368,2432,2464,2496,2560,2576,2592,2624,2640,2688,2696,2720,2728,2730,2752,2816,2832,2848,2880,2896,2944,2976,3008,3072,3104,3136,3200,3208,3232,3264,3272,3328,3360,3364,3392,3456,3488,3492,3520,3584,3600,3616,3632,3648,3664,3712,3720,3744,3752,3776,3784,3840,3856,3872,3888,3904,3920,3968,4000,4032,4096,4160,4224,4288,4352,4416,4480,4544,4608,4624,4672,4736,4752,4800,4864,4880,4928,4992,5008,5056,5120,5184,5248,5312,5376,5440,5504,5568,5632,5648,5696,5760,5776,5824,5888,5904,5952,6016,6032,6080,6144,6176,6208,6240,6272,6280,6304,6336,6368,6400,6432,6436,6464,6496,6528,6536,6560,6592,6624,6656,6672,6688,6720,6736,6752,6784,6792,6800,6816,6824,6826,6848,6864,6880,6912,6928,6944,6948,6976,6992,7008,7012,7040,7048,7056,7064,7072,7080,7104,7120,7136,7168,7200,7232,7264,7296,7304,7328,7360,7368,7392,7424,7456,7460,7488,7520,7552,7560,7584,7588,7616,7624,7648,7680,7696,7712,7728,7744,7760,7776,7792,7808,7816,7824,7840,7848,7850,7856,7872,7880,7888,7904,7912,7920,7936,7952,7968,7972,7984,8000,8016,8032,8036,8048,8064,8072,8080,8088,8096,8100,8104,8106,8112,8116,8120,8128,8136,8144,8152,8160,8164,8168,8170,8172,8176,8180,8184,8186,8188,8190,8191]
private def a14g0 : List ℕ := [0,64,128,192,256,320,384,448,512,528,576,640]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c0 : {v : ℕ // counts 14 masks14 a14g0 = v} :=
  ⟨231, by decide +kernel⟩
private def a14g1 : List ℕ := [704,768,784,832,896,960,1024,1088,1152,1216,1280,1344]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c1 : {v : ℕ // counts 14 masks14 a14g1 = v} :=
  ⟨41, by decide +kernel⟩
private def a14g2 : List ℕ := [1408,1472,1536,1552,1600,1664,1728,1792,1808,1856,1920,1984]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c2 : {v : ℕ // counts 14 masks14 a14g2 = v} :=
  ⟨25, by decide +kernel⟩
private def a14g3 : List ℕ := [2048,2080,2112,2176,2184,2208,2240,2304,2336,2340,2368,2432]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c3 : {v : ℕ // counts 14 masks14 a14g3 = v} :=
  ⟨33, by decide +kernel⟩
private def a14g4 : List ℕ := [2464,2496,2560,2576,2592,2624,2640,2688,2696,2720,2728,2730]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c4 : {v : ℕ // counts 14 masks14 a14g4 = v} :=
  ⟨13, by decide +kernel⟩
private def a14g5 : List ℕ := [2752,2816,2832,2848,2880,2896,2944,2976,3008,3072,3104,3136]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c5 : {v : ℕ // counts 14 masks14 a14g5 = v} :=
  ⟨15, by decide +kernel⟩
private def a14g6 : List ℕ := [3200,3208,3232,3264,3272,3328,3360,3364,3392,3456,3488,3492]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c6 : {v : ℕ // counts 14 masks14 a14g6 = v} :=
  ⟨12, by decide +kernel⟩
private def a14g7 : List ℕ := [3520,3584,3600,3616,3632,3648,3664,3712,3720,3744,3752,3776]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c7 : {v : ℕ // counts 14 masks14 a14g7 = v} :=
  ⟨12, by decide +kernel⟩
private def a14g8 : List ℕ := [3784,3840,3856,3872,3888,3904,3920,3968,4000,4032,4096,4160]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c8 : {v : ℕ // counts 14 masks14 a14g8 = v} :=
  ⟨120, by decide +kernel⟩
private def a14g9 : List ℕ := [4224,4288,4352,4416,4480,4544,4608,4624,4672,4736,4752,4800]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c9 : {v : ℕ // counts 14 masks14 a14g9 = v} :=
  ⟨32, by decide +kernel⟩
private def a14g10 : List ℕ := [4864,4880,4928,4992,5008,5056,5120,5184,5248,5312,5376,5440]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c10 : {v : ℕ // counts 14 masks14 a14g10 = v} :=
  ⟨26, by decide +kernel⟩
private def a14g11 : List ℕ := [5504,5568,5632,5648,5696,5760,5776,5824,5888,5904,5952,6016]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c11 : {v : ℕ // counts 14 masks14 a14g11 = v} :=
  ⟨13, by decide +kernel⟩
private def a14g12 : List ℕ := [6032,6080,6144,6176,6208,6240,6272,6280,6304,6336,6368,6400]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c12 : {v : ℕ // counts 14 masks14 a14g12 = v} :=
  ⟨57, by decide +kernel⟩
private def a14g13 : List ℕ := [6432,6436,6464,6496,6528,6536,6560,6592,6624,6656,6672,6688]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c13 : {v : ℕ // counts 14 masks14 a14g13 = v} :=
  ⟨15, by decide +kernel⟩
private def a14g14 : List ℕ := [6720,6736,6752,6784,6792,6800,6816,6824,6826,6848,6864,6880]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c14 : {v : ℕ // counts 14 masks14 a14g14 = v} :=
  ⟨12, by decide +kernel⟩
private def a14g15 : List ℕ := [6912,6928,6944,6948,6976,6992,7008,7012,7040,7048,7056,7064]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c15 : {v : ℕ // counts 14 masks14 a14g15 = v} :=
  ⟨12, by decide +kernel⟩
private def a14g16 : List ℕ := [7072,7080,7104,7120,7136,7168,7200,7232,7264,7296,7304,7328]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c16 : {v : ℕ // counts 14 masks14 a14g16 = v} :=
  ⟨30, by decide +kernel⟩
private def a14g17 : List ℕ := [7360,7368,7392,7424,7456,7460,7488,7520,7552,7560,7584,7588]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c17 : {v : ℕ // counts 14 masks14 a14g17 = v} :=
  ⟨13, by decide +kernel⟩
private def a14g18 : List ℕ := [7616,7624,7648,7680,7696,7712,7728,7744,7760,7776,7792,7808]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c18 : {v : ℕ // counts 14 masks14 a14g18 = v} :=
  ⟨19, by decide +kernel⟩
private def a14g19 : List ℕ := [7816,7824,7840,7848,7850,7856,7872,7880,7888,7904,7912,7920]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c19 : {v : ℕ // counts 14 masks14 a14g19 = v} :=
  ⟨12, by decide +kernel⟩
private def a14g20 : List ℕ := [7936,7952,7968,7972,7984,8000,8016,8032,8036,8048,8064,8072]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c20 : {v : ℕ // counts 14 masks14 a14g20 = v} :=
  ⟨16, by decide +kernel⟩
private def a14g21 : List ℕ := [8080,8088,8096,8100,8104,8106,8112,8116,8120,8128,8136,8144]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c21 : {v : ℕ // counts 14 masks14 a14g21 = v} :=
  ⟨12, by decide +kernel⟩
private def a14g22 : List ℕ := [8152,8160,8164,8168,8170,8172,8176,8180,8184,8186,8188,8190]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c22 : {v : ℕ // counts 14 masks14 a14g22 = v} :=
  ⟨12, by decide +kernel⟩
private def a14g23 : List ℕ := [8191]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound14c23 : {v : ℕ // counts 14 masks14 a14g23 = v} :=
  ⟨1, by decide +kernel⟩
private def groups14 : List (List ℕ) := [a14g0,a14g1,a14g2,a14g3,a14g4,a14g5,a14g6,a14g7,a14g8,a14g9,a14g10,a14g11,a14g12,a14g13,a14g14,a14g15,a14g16,a14g17,a14g18,a14g19,a14g20,a14g21,a14g22,a14g23]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact14 : a343419 14 = table 14 := by
  have hm : masks 14 = masks14 := by decide +kernel
  have hg : groups14.flatten = masks14 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 14 masks14 groups14 hm hg).trans_eq
    have h0 : counts 14 masks14 a14g0 = 231 := bound14c0.property
    have h1 : counts 14 masks14 a14g1 = 41 := bound14c1.property
    have h2 : counts 14 masks14 a14g2 = 25 := bound14c2.property
    have h3 : counts 14 masks14 a14g3 = 33 := bound14c3.property
    have h4 : counts 14 masks14 a14g4 = 13 := bound14c4.property
    have h5 : counts 14 masks14 a14g5 = 15 := bound14c5.property
    have h6 : counts 14 masks14 a14g6 = 12 := bound14c6.property
    have h7 : counts 14 masks14 a14g7 = 12 := bound14c7.property
    have h8 : counts 14 masks14 a14g8 = 120 := bound14c8.property
    have h9 : counts 14 masks14 a14g9 = 32 := bound14c9.property
    have h10 : counts 14 masks14 a14g10 = 26 := bound14c10.property
    have h11 : counts 14 masks14 a14g11 = 13 := bound14c11.property
    have h12 : counts 14 masks14 a14g12 = 57 := bound14c12.property
    have h13 : counts 14 masks14 a14g13 = 15 := bound14c13.property
    have h14 : counts 14 masks14 a14g14 = 12 := bound14c14.property
    have h15 : counts 14 masks14 a14g15 = 12 := bound14c15.property
    have h16 : counts 14 masks14 a14g16 = 30 := bound14c16.property
    have h17 : counts 14 masks14 a14g17 = 13 := bound14c17.property
    have h18 : counts 14 masks14 a14g18 = 19 := bound14c18.property
    have h19 : counts 14 masks14 a14g19 = 12 := bound14c19.property
    have h20 : counts 14 masks14 a14g20 = 16 := bound14c20.property
    have h21 : counts 14 masks14 a14g21 = 12 := bound14c21.property
    have h22 : counts 14 masks14 a14g22 = 12 := bound14c22.property
    have h23 : counts 14 masks14 a14g23 = 1 := bound14c23.property
    simp only [groups14, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]
    rfl
  · have hw : witnessCheck 14 (witnesses 14) = true := by decide +kernel
    have hl : (witnesses 14).length = table 14 := by decide +kernel
    exact hl ▸ lower_bound 14 (witnesses 14) hw

private def masks15 : List ℕ := [0,128,256,384,512,528,640,768,896,1024,1152,1280,1408,1536,1552,1664,1792,1920,2048,2080,2176,2184,2304,2336,2340,2432,2560,2576,2592,2688,2816,2848,2944,3072,3104,3200,3208,3328,3360,3456,3584,3600,3616,3632,3712,3840,3872,3968,4096,4224,4352,4480,4608,4624,4736,4752,4864,4992,5120,5248,5376,5504,5632,5648,5760,5776,5888,6016,6144,6176,6272,6280,6400,6432,6436,6528,6536,6656,6672,6688,6784,6800,6912,6944,6948,7040,7168,7200,7296,7304,7424,7456,7552,7560,7680,7696,7712,7728,7808,7824,7936,7968,8064,8192,8256,8320,8384,8448,8512,8576,8640,8704,8720,8768,8832,8896,8960,8976,9024,9088,9152,9216,9280,9344,9408,9472,9536,9600,9664,9728,9744,9792,9856,9920,9984,10000,10048,10112,10176,10240,10272,10304,10368,10376,10400,10432,10496,10528,10532,10560,10624,10656,10688,10752,10768,10784,10816,10832,10880,10888,10912,10920,10922,10944,11008,11024,11040,11072,11088,11136,11168,11200,11264,11296,11328,11392,11400,11424,11456,11464,11520,11552,11556,11584,11648,11680,11684,11712,11776,11792,11808,11824,11840,11856,11904,11912,11936,11944,11968,11976,12032,12048,12064,12080,12096,12112,12160,12192,12224,12288,12352,12416,12480,12544,12608,12672,12736,12800,12816,12864,12928,12944,12992,13056,13072,13120,13184,13200,13248,13312,13376,13440,13504,13568,13632,13696,13760,13824,13840,13888,13952,13968,14016,14080,14096,14144,14208,14224,14272,14336,14368,14400,14432,14464,14472,14496,14528,14560,14592,14624,14628,14656,14688,14720,14728,14752,14784,14816,14848,14864,14880,14912,14928,14944,14976,14984,14992,15008,15016,15018,15040,15056,15072,15104,15120,15136,15140,15168,15184,15200,15204,15232,15240,15248,15256,15264,15272,15296,15312,15328,15360,15392,15424,15456,15488,15496,15520,15552,15560,15584,15616,15648,15652,15680,15712,15744,15752,15776,15780,15808,15816,15840,15872,15888,15904,15920,15936,15952,15968,15984,16000,16008,16016,16032,16040,16042,16048,16064,16072,16080,16096,16104,16112,16128,16144,16160,16164,16176,16192,16208,16224,16228,16240,16256,16264,16272,16280,16288,16292,16296,16298,16304,16308,16312,16320,16328,16336,16344,16352,16356,16360,16362,16364,16368,16372,16376,16378,16380,16382,16383]
private def a15g0 : List ℕ := [0,128,256,384,512,528,640,768,896,1024,1152,1280]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c0 : {v : ℕ // counts 15 masks15 a15g0 = v} :=
  ⟨342, by decide +kernel⟩
private def a15g1 : List ℕ := [1408,1536,1552,1664,1792,1920,2048,2080,2176,2184,2304,2336]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c1 : {v : ℕ // counts 15 masks15 a15g1 = v} :=
  ⟨44, by decide +kernel⟩
private def a15g2 : List ℕ := [2340,2432,2560,2576,2592,2688,2816,2848,2944,3072,3104,3200]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c2 : {v : ℕ // counts 15 masks15 a15g2 = v} :=
  ⟨26, by decide +kernel⟩
private def a15g3 : List ℕ := [3208,3328,3360,3456,3584,3600,3616,3632,3712,3840,3872,3968]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c3 : {v : ℕ // counts 15 masks15 a15g3 = v} :=
  ⟨24, by decide +kernel⟩
private def a15g4 : List ℕ := [4096,4224,4352,4480,4608,4624,4736,4752,4864,4992,5120,5248]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c4 : {v : ℕ // counts 15 masks15 a15g4 = v} :=
  ⟨52, by decide +kernel⟩
private def a15g5 : List ℕ := [5376,5504,5632,5648,5760,5776,5888,6016,6144,6176,6272,6280]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c5 : {v : ℕ // counts 15 masks15 a15g5 = v} :=
  ⟨20, by decide +kernel⟩
private def a15g6 : List ℕ := [6400,6432,6436,6528,6536,6656,6672,6688,6784,6800,6912,6944]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c6 : {v : ℕ // counts 15 masks15 a15g6 = v} :=
  ⟨13, by decide +kernel⟩
private def a15g7 : List ℕ := [6948,7040,7168,7200,7296,7304,7424,7456,7552,7560,7680,7696]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c7 : {v : ℕ // counts 15 masks15 a15g7 = v} :=
  ⟨13, by decide +kernel⟩
private def a15g8 : List ℕ := [7712,7728,7808,7824,7936,7968,8064,8192,8256,8320,8384,8448]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c8 : {v : ℕ // counts 15 masks15 a15g8 = v} :=
  ⟨134, by decide +kernel⟩
private def a15g9 : List ℕ := [8512,8576,8640,8704,8720,8768,8832,8896,8960,8976,9024,9088]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c9 : {v : ℕ // counts 15 masks15 a15g9 = v} :=
  ⟨31, by decide +kernel⟩
private def a15g10 : List ℕ := [9152,9216,9280,9344,9408,9472,9536,9600,9664,9728,9744,9792]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c10 : {v : ℕ // counts 15 masks15 a15g10 = v} :=
  ⟨26, by decide +kernel⟩
private def a15g11 : List ℕ := [9856,9920,9984,10000,10048,10112,10176,10240,10272,10304,10368,10376]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c11 : {v : ℕ // counts 15 masks15 a15g11 = v} :=
  ⟨27, by decide +kernel⟩
private def a15g12 : List ℕ := [10400,10432,10496,10528,10532,10560,10624,10656,10688,10752,10768,10784]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c12 : {v : ℕ // counts 15 masks15 a15g12 = v} :=
  ⟨13, by decide +kernel⟩
private def a15g13 : List ℕ := [10816,10832,10880,10888,10912,10920,10922,10944,11008,11024,11040,11072]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c13 : {v : ℕ // counts 15 masks15 a15g13 = v} :=
  ⟨12, by decide +kernel⟩
private def a15g14 : List ℕ := [11088,11136,11168,11200,11264,11296,11328,11392,11400,11424,11456,11464]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c14 : {v : ℕ // counts 15 masks15 a15g14 = v} :=
  ⟨13, by decide +kernel⟩
private def a15g15 : List ℕ := [11520,11552,11556,11584,11648,11680,11684,11712,11776,11792,11808,11824]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c15 : {v : ℕ // counts 15 masks15 a15g15 = v} :=
  ⟨12, by decide +kernel⟩
private def a15g16 : List ℕ := [11840,11856,11904,11912,11936,11944,11968,11976,12032,12048,12064,12080]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c16 : {v : ℕ // counts 15 masks15 a15g16 = v} :=
  ⟨12, by decide +kernel⟩
private def a15g17 : List ℕ := [12096,12112,12160,12192,12224,12288,12352,12416,12480,12544,12608,12672]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c17 : {v : ℕ // counts 15 masks15 a15g17 = v} :=
  ⟨67, by decide +kernel⟩
private def a15g18 : List ℕ := [12736,12800,12816,12864,12928,12944,12992,13056,13072,13120,13184,13200]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c18 : {v : ℕ // counts 15 masks15 a15g18 = v} :=
  ⟨13, by decide +kernel⟩
private def a15g19 : List ℕ := [13248,13312,13376,13440,13504,13568,13632,13696,13760,13824,13840,13888]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c19 : {v : ℕ // counts 15 masks15 a15g19 = v} :=
  ⟨15, by decide +kernel⟩
private def a15g20 : List ℕ := [13952,13968,14016,14080,14096,14144,14208,14224,14272,14336,14368,14400]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c20 : {v : ℕ // counts 15 masks15 a15g20 = v} :=
  ⟨31, by decide +kernel⟩
private def a15g21 : List ℕ := [14432,14464,14472,14496,14528,14560,14592,14624,14628,14656,14688,14720]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c21 : {v : ℕ // counts 15 masks15 a15g21 = v} :=
  ⟨13, by decide +kernel⟩
private def a15g22 : List ℕ := [14728,14752,14784,14816,14848,14864,14880,14912,14928,14944,14976,14984]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c22 : {v : ℕ // counts 15 masks15 a15g22 = v} :=
  ⟨13, by decide +kernel⟩
private def a15g23 : List ℕ := [14992,15008,15016,15018,15040,15056,15072,15104,15120,15136,15140,15168]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c23 : {v : ℕ // counts 15 masks15 a15g23 = v} :=
  ⟨12, by decide +kernel⟩
private def a15g24 : List ℕ := [15184,15200,15204,15232,15240,15248,15256,15264,15272,15296,15312,15328]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c24 : {v : ℕ // counts 15 masks15 a15g24 = v} :=
  ⟨12, by decide +kernel⟩
private def a15g25 : List ℕ := [15360,15392,15424,15456,15488,15496,15520,15552,15560,15584,15616,15648]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c25 : {v : ℕ // counts 15 masks15 a15g25 = v} :=
  ⟨20, by decide +kernel⟩
private def a15g26 : List ℕ := [15652,15680,15712,15744,15752,15776,15780,15808,15816,15840,15872,15888]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c26 : {v : ℕ // counts 15 masks15 a15g26 = v} :=
  ⟨15, by decide +kernel⟩
private def a15g27 : List ℕ := [15904,15920,15936,15952,15968,15984,16000,16008,16016,16032,16040,16042]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c27 : {v : ℕ // counts 15 masks15 a15g27 = v} :=
  ⟨12, by decide +kernel⟩
private def a15g28 : List ℕ := [16048,16064,16072,16080,16096,16104,16112,16128,16144,16160,16164,16176]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c28 : {v : ℕ // counts 15 masks15 a15g28 = v} :=
  ⟨13, by decide +kernel⟩
private def a15g29 : List ℕ := [16192,16208,16224,16228,16240,16256,16264,16272,16280,16288,16292,16296]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c29 : {v : ℕ // counts 15 masks15 a15g29 = v} :=
  ⟨12, by decide +kernel⟩
private def a15g30 : List ℕ := [16298,16304,16308,16312,16320,16328,16336,16344,16352,16356,16360,16362]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c30 : {v : ℕ // counts 15 masks15 a15g30 = v} :=
  ⟨12, by decide +kernel⟩
private def a15g31 : List ℕ := [16364,16368,16372,16376,16378,16380,16382,16383]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private def bound15c31 : {v : ℕ // counts 15 masks15 a15g31 = v} :=
  ⟨8, by decide +kernel⟩
private def groups15 : List (List ℕ) := [a15g0,a15g1,a15g2,a15g3,a15g4,a15g5,a15g6,a15g7,a15g8,a15g9,a15g10,a15g11,a15g12,a15g13,a15g14,a15g15,a15g16,a15g17,a15g18,a15g19,a15g20,a15g21,a15g22,a15g23,a15g24,a15g25,a15g26,a15g27,a15g28,a15g29,a15g30,a15g31]
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 64000 in
private theorem exact15 : a343419 15 = table 15 := by
  have hm : masks 15 = masks15 := by decide +kernel
  have hg : groups15.flatten = masks15 := by decide +kernel
  apply Nat.le_antisymm
  · apply (upper_grouped 15 masks15 groups15 hm hg).trans_eq
    have h0 : counts 15 masks15 a15g0 = 342 := bound15c0.property
    have h1 : counts 15 masks15 a15g1 = 44 := bound15c1.property
    have h2 : counts 15 masks15 a15g2 = 26 := bound15c2.property
    have h3 : counts 15 masks15 a15g3 = 24 := bound15c3.property
    have h4 : counts 15 masks15 a15g4 = 52 := bound15c4.property
    have h5 : counts 15 masks15 a15g5 = 20 := bound15c5.property
    have h6 : counts 15 masks15 a15g6 = 13 := bound15c6.property
    have h7 : counts 15 masks15 a15g7 = 13 := bound15c7.property
    have h8 : counts 15 masks15 a15g8 = 134 := bound15c8.property
    have h9 : counts 15 masks15 a15g9 = 31 := bound15c9.property
    have h10 : counts 15 masks15 a15g10 = 26 := bound15c10.property
    have h11 : counts 15 masks15 a15g11 = 27 := bound15c11.property
    have h12 : counts 15 masks15 a15g12 = 13 := bound15c12.property
    have h13 : counts 15 masks15 a15g13 = 12 := bound15c13.property
    have h14 : counts 15 masks15 a15g14 = 13 := bound15c14.property
    have h15 : counts 15 masks15 a15g15 = 12 := bound15c15.property
    have h16 : counts 15 masks15 a15g16 = 12 := bound15c16.property
    have h17 : counts 15 masks15 a15g17 = 67 := bound15c17.property
    have h18 : counts 15 masks15 a15g18 = 13 := bound15c18.property
    have h19 : counts 15 masks15 a15g19 = 15 := bound15c19.property
    have h20 : counts 15 masks15 a15g20 = 31 := bound15c20.property
    have h21 : counts 15 masks15 a15g21 = 13 := bound15c21.property
    have h22 : counts 15 masks15 a15g22 = 13 := bound15c22.property
    have h23 : counts 15 masks15 a15g23 = 12 := bound15c23.property
    have h24 : counts 15 masks15 a15g24 = 12 := bound15c24.property
    have h25 : counts 15 masks15 a15g25 = 20 := bound15c25.property
    have h26 : counts 15 masks15 a15g26 = 15 := bound15c26.property
    have h27 : counts 15 masks15 a15g27 = 12 := bound15c27.property
    have h28 : counts 15 masks15 a15g28 = 13 := bound15c28.property
    have h29 : counts 15 masks15 a15g29 = 12 := bound15c29.property
    have h30 : counts 15 masks15 a15g30 = 12 := bound15c30.property
    have h31 : counts 15 masks15 a15g31 = 8 := bound15c31.property
    simp only [groups15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31]
    rfl
  · have hw : witnessCheck 15 (witnesses 15) = true := by decide +kernel
    have hl : (witnesses 15).length = table 15 := by decide +kernel
    exact hl ▸ lower_bound 15 (witnesses 15) hw

theorem exact_table (n : ℕ) (hn : n ≤ 15) : a343419 n = table n := by
  interval_cases n
  · exact exact0
  · exact exact1
  · exact exact2
  · exact exact3
  · exact exact4
  · exact exact5
  · exact exact6
  · exact exact7
  · exact exact8
  · exact exact9
  · exact exact10
  · exact exact11
  · exact exact12
  · exact exact13
  · exact exact14
  · exact exact15

end DifferencePatterns

theorem OMA.solution : OMA.R_oeis_a343419_R2.H1 := by
  intro n hn hmax
  rw [DifferencePatterns.exact_table n hmax, DifferencePatterns.exact_table (n-1) (by omega)]
  interval_cases n <;> decide
