"""Use prechecked Lucas witnesses for the rare, very large primality tests."""
import re

HARD=re.compile(r"(?<!\d)(2139127681|4278255361|8831418697|2932031007403)(?!\d)")

def optimize(text):
    if not HARD.search(text) or "import NightQuadFast" in text:
        return text
    text=text.replace("import NightQuadWindows\n","import NightQuadWindows\nimport NightQuadFast\n")
    return re.sub(r"chunk_window \(ws:=(ws\d+)\) \(by decide \+kernel\)",
                  r"chunk_window (ws:=\1) (by rw [←fastChunk_eq]; decide +kernel)",text)
