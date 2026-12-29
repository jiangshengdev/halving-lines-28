"""Draw a halving line using the exact integer witness in Certificate.lean."""
from ast import literal_eval
from itertools import combinations
from pathlib import Path
from sys import argv

from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
pdfmetrics.registerFont(TTFont('EmptyFont', 'Vera.ttf'))


def determinant(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def read_points():
    src = Path(__file__).resolve().parents[1] / "lean/H28/Certificate.lean"
    data = src.read_text().split("def pointsZ : List ZPoint :=")[1].split("def testZ")[0]
    points = literal_eval(data.strip())
    seed = [(-4,6), (-12,7), (-21,9), (-34,12), (-38,13),
            (-31,11), (-18,7), (-11,4), (-16,-65)]
    orbit = {(0,0)} | {p for x,y in seed for p in [(x,y), (-y,x-y), (y-x,-x)]}
    values = [abs(determinant(a,b,c)) for a,b,c in combinations(points, 3)]
    splits = sum(sum(determinant(a,b,c) > 0 for c in points) == 13
                 for a,b in combinations(points, 2))
    if (len(points), set(points), len(values), min(values), splits) != (28, orbit, 3276, 1, 63):
        raise ValueError("Unexpected integer witness")
    if [sum((17*x+12*y+222)*sign > 0 for x,y in points) for sign in [-1,1]] != [13,13]:
        raise ValueError("Unexpected illustrated line")
    return points


def draw(dest, points):
    page = Canvas(dest, pagesize=(220,220), initialFontName="EmptyFont", invariant=1, pageCompression=1)
    page.setTitle("One halving line through two of the 28 points")
    page.setAuthor("Halving Lines on 28 Points")
    page.translate(96,124)
    page.scale(1.75,1.75)
    left, right, bottom, top = -54,70,-70,54
    def line(y):
        return -(222+12*y)/17
    def region(x, color):
        poly = page.beginPath()
        poly.moveTo(x, bottom)
        poly.lineTo(x, top)
        poly.lineTo(line(top), top)
        poly.lineTo(line(bottom), bottom)
        poly.close()
        page.setFillGray(color)
        page.drawPath(poly, stroke=0, fill=1)
    region(left, 0.89)
    region(right, 0.985)
    page.setStrokeGray(0)
    page.setLineWidth(0.5)
    page.line(line(bottom), bottom, line(top), top)
    for x,y in points:
        side = 17*x+12*y+222
        if side == 0:
            page.setFillGray(1)
            page.setLineWidth(0.82)
            page.circle(x, y, 1.58, stroke=1, fill=1)
        elif side > 0:
            page.setFillGray(0)
            page.circle(x, y, 1.18, stroke=0, fill=1)
        else:
            page.setFillGray(0)
            page.rect(x-0.88, y-0.88, 1.76, 1.76, stroke=0, fill=1)
    page.showPage()
    page.save()


if __name__ == "__main__":
    draw(argv[1], read_points())
