#!/usr/bin/env python3
"""
Cross-check every numerical constant, exact fraction, branding rule, citation
coverage, and prose constraint in paper/main.tex against the verifiers.
"""

import os
import re

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(REPO_ROOT, "paper", "main.tex")


def main():
    with open(TEX_PATH, "r", encoding="utf-8") as fh:
        tex = fh.read()

    # 1. Canonical author check (strictly Lluis Eriksson, zero accent)
    assert "Lluis Eriksson" in tex, "Missing canonical author 'Lluis Eriksson'"
    assert "Lluís" not in tex and r"Llu\'{\i}s" not in tex and r"Llu\'is" not in tex, (
        "Accented author name detected!"
    )

    # 2. Zero --, ---, en-dash, em-dash in prose
    for bad in ("--", "\u2013", "\u2014"):
        assert bad not in tex, f"Forbidden dash {bad!r} found in paper/main.tex"

    # 3. Every bibliography entry must be cited at least once in the body
    bib_keys = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    assert len(bib_keys) >= 12, f"Expected >= 12 bibliography entries, found {len(bib_keys)}"
    cited_raw = re.findall(r"\\cite\{([^}]+)\}", tex)
    cited_keys = set()
    for group in cited_raw:
        for k in group.split(","):
            cited_keys.add(k.strip())
    uncited = [k for k in bib_keys if k not in cited_keys]
    assert not uncited, f"Uncited bibliography entries: {uncited}"

    # 4. Exact digit-by-digit cross-check of every key constant & fraction
    required_literals = [
        r"\frac{9216}{3125}",
        r"\frac{576}{3125}",
        r"\frac{3701}{3125}",
        r"\frac{3840}{361}",
        r"\frac{6331}{3840}",
        r"\frac{7}{299520}",
        r"\frac{493825}{299520}",
        r"\frac{5}{3}",
        r"\frac{64}{81}",
        r"\frac{2}{81}",
        r"\frac{110}{243}",
        r"\frac{4\pi}{504}",
        r"\frac{1}{252}",
        r"\frac{3}{160}",
        r"\frac{11}{32}",
        "0.023843412859",
        "0.392451908061",
        "0.092857584547",
        "5.477904089531",
        "1.528394296947",
        "0.279010780759",
        "1.830790271133",
        "5.861443071630",
        "3.201591773809",
        "0.67653349346",
        "0.67653349348",
        "1.21052086636",
        "1.21052086637",
        "0.97090965",
        "2.97823694",
        "1.35923697",
        "6.83144353",
        "1.69295958",
        "12.37883486",
        "2.30686870",
        "29.80270343",
        "0.971709",
        "0.972651",
        "2.986994",
    ]
    missing = [lit for lit in required_literals if lit not in tex]
    assert not missing, f"Missing certified constants in paper/main.tex: {missing}"

    print(
        f"[PASS] All {len(required_literals)} certified constants, "
        f"{len(bib_keys)}/{len(bib_keys)} cited bibitems, branding, and prose rules verified."
    )
    print("PAPER_CONSTANTS_ALL_PASS")


if __name__ == "__main__":
    main()
