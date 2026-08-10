import Lake
open Lake DSL

/-
  WcyOcLean — formal hardening of WCY1 Theorem 1 (F ⊆ T₀).
  Lean core only; NO mathlib dependency (fast, self-contained build).
-/
package wcyoclean where

@[default_target]
lean_lib WcyOcLean where
  -- Coatom-note modules: Ternary + Theory (T0 core, T0 = Pol({0})),
  -- Coatom (the coatom theorem, self-contained Slupecki-style argument).
  roots := #[`WcyOcLean.Ternary, `WcyOcLean.Theory, `WcyOcLean.Coatom]
