import Mathlib

universe u

theorem main (W V : Set ZFSet.{u}) (hW : ¬ Small.{u} W) :
    ¬ (Cardinal.mk W < Cardinal.mk V) := by sorry