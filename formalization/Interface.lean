module
public import Statement

/-!
# Proof-side interface
Five independent obligations. No value of this structure is provided.
Each eventual comparison target must prove the closed proposition itself.
-/
namespace FoldManifolds

/-- Types required of a future proof package. No field is supplied as an assumption. -/
public structure Obligations : Prop where
  theorem_A : TheoremA
  theorem_B : TheoremB
  theorem_C : TheoremC
  theorem_8_3 : Theorem8_3
  theorem_10_6 : Theorem10_6

end FoldManifolds
