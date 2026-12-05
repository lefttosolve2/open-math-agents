import OMAStatements.S_mo_191593
import Mathlib

namespace OMA.P_mo_191593

def tab (c : ℕ) (i j : Fin 10) : Fin 10 :=
  ⟨(c / 10 ^ (10 * i.val + j.val)) % 10, Nat.mod_lt _ (by norm_num)⟩

def cL : ℕ := 6492871503861495327072893064512541097638173042589638567190424103562987936814072509752381645027684319
def cM : ℕ := 4257806139538126049778461923500794631582347502891626093578416123489075851097426319625437089038715624
def cI : ℕ := 18294376970064855132529531488977136004268106791730584522639446340550629988732711095368847135201692476710243903417298865590615702281436497583337896211582075440692587129344665901387074428065562391371908
def cLr : ℕ := 7549280631591846327067931258044032871965128035749638567190422104596387962704815383716045290465932718
def cLc : ℕ := 2879034651145869273097124650837204183965894035712660938215474167508392352697081453817462090635219478
def cMr : ℕ := 563791824170492856348961723507185264039237068941562384159073419056782594183027680275436919652307148
def cMc : ℕ := 273895416176425893068519703244097563182290613487573284165093549021768541068729386327490519185302647

def inv (q : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  (⟨(cI / 100 ^ (10 * q.1.val + q.2.val)) % 100 / 10 % 10, Nat.mod_lt _ (by norm_num)⟩,
   ⟨(cI / 100 ^ (10 * q.1.val + q.2.val)) % 100 % 10, Nat.mod_lt _ (by norm_num)⟩)

theorem hLr : ∀ i j : Fin 10, tab cLr i (tab cL i j) = j := by decide
theorem hLc : ∀ i j : Fin 10, tab cLc j (tab cL i j) = i := by decide
theorem hMr : ∀ i j : Fin 10, tab cMr i (tab cM i j) = j := by decide
theorem hMc : ∀ i j : Fin 10, tab cMc j (tab cM i j) = i := by decide
theorem hI : ∀ i j : Fin 10, inv (tab cL i j, tab cM i j) = (i, j) := by decide

end OMA.P_mo_191593

theorem OMA.solution : type_of% @OMA.S_mo_191593.main := by
  refine ⟨OMA.P_mo_191593.tab OMA.P_mo_191593.cL, OMA.P_mo_191593.tab OMA.P_mo_191593.cM, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i a b h
    rw [← OMA.P_mo_191593.hLr i a, ← OMA.P_mo_191593.hLr i b, h]
  · intro j a b h
    simp only at h
    rw [← OMA.P_mo_191593.hLc a j, ← OMA.P_mo_191593.hLc b j, h]
  · intro i a b h
    rw [← OMA.P_mo_191593.hMr i a, ← OMA.P_mo_191593.hMr i b, h]
  · intro j a b h
    simp only at h
    rw [← OMA.P_mo_191593.hMc a j, ← OMA.P_mo_191593.hMc b j, h]
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only at h
    rw [← OMA.P_mo_191593.hI a1 a2, ← OMA.P_mo_191593.hI b1 b2, h]
