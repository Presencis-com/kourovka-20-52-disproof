# Kourovka Notebook Problem 20.52 — Independent Zero-Axiom Disproof

An independent, Feit-Thompson-free Lean 4 (`v4.36.0` + `Mathlib v4.36.0`) disproof of **Kourovka Notebook Problem 20.52** (D. MacHale), establishing unconditionally that no finite non-abelian group $G$ of odd order satisfies $|G| - k(G) = 262{,}144$ ($m = 16{,}384$).

- **Modules:** 96 library modules (+ challenge & solution wrappers), 63,438 Lean lines, **zero `sorry`**, **zero `native_decide`**, strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Standalone solvability theorem:** Proves `odd_order_solvable_le_442368` directly inside the Lean kernel without assuming the Feit-Thompson Odd Order Theorem.
- **Proof Ledger:** [https://presencis.dev/proofs/kourovka-20-52/](https://presencis.dev/proofs/kourovka-20-52/)
- **Independent prior work:** Developed independently on 2026-12-16 alongside Sohaib Ali's independent disproof at $m = 16{,}384$ submitted on 2026-12-15 (`SohaibAli9/math-research`, `google-deepmind/formal-conjectures#10598`).

## License

Apache License 2.0 (see `LICENSE`).
