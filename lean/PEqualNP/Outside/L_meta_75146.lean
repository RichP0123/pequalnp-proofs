import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_75146
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [5, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [11, 21]⟩], 22⟩
theorem earlier (C : Circuit) (n : ℕ)
    (h : ∀ j : Fin C.gates.length, ∀ i ∈ (NestedCover.gateAt C j.val).inputs, i < n+j.val) :
    NestedCover.ReadsBack n C := fun j hj => h ⟨j,hj⟩
theorem checked : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074405 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, earlier witness 10 (by decide +kernel), by decide, by decide +kernel⟩
  simp [FanInTwo, witness] <;> decide
end PEqualNP.Outside.L_meta_75146

theorem PEqualNP.Outside.L_meta_75146 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074405 (5 * i.val + j.val)) C := @PEqualNP.Outside.L_meta_75146.checked
